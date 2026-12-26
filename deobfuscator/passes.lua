-- Reversible Hercules source transformations.

local Ast = require("deobfuscator/ast")
local T = require("deobfuscator/transform")

local Passes = {}

local function node(tag, fields)
    return T.node(tag, fields)
end

local function is_name(n, name) return T.is_name(n, name) end
local function is_number(n, value) return T.is_number(n, value) end
local function is_binary(n, op) return T.is_binary(n, op) end

local function contains_name(value, name, seen)
    local found = false
    T.walk(value, function(n)
        if n.tag == "name" and n.name == name then found = true end
    end, seen)
    return found
end

local function build_name_index(root)
    local index = { parents = {}, locations = {}, shared = false }
    local seen = {}
    local function visit(value, parent)
        if type(value) ~= "table" then return end
        if seen[value] then
            index.shared = true
            return
        end
        seen[value] = true
        index.parents[value] = parent
        if value.tag == "name" then
            local locations = index.locations[value.name]
            if not locations then
                locations = {}
                index.locations[value.name] = locations
            end
            locations[#locations + 1] = value
        end
        for _, child in pairs(value) do
            if type(child) == "table" then visit(child, value) end
        end
    end
    visit(root, nil)
    return index
end

local function contains_name_except(value, name, except, ctx)
    local index = ctx and ctx.name_index
    if ctx and (not index or ctx.name_index_dirty) then
        index = build_name_index(ctx.root_node)
        ctx.name_index = index
        ctx.name_index_dirty = false
    end
    if index and not index.shared and (except == value or index.parents[except]) then
        for _, location in ipairs(index.locations[name] or {}) do
            local current = location
            local inside = false
            while current do
                if current == except then inside = true; break end
                current = index.parents[current]
            end
            if not inside then return true end
        end
        return false
    end
    local found = false
    T.walk(value, function(n)
        if n.tag == "name" and n.name == name then found = true end
    end, { [except] = true })
    return found
end

local function eval(n, ctx)
    return T.eval_const(n, ctx)
end

local function set_value(env, name, value)
    env.values[name] = value
    env.explicit[name] = true
end

-- Evaluate a pure, straight-line IIFE. Hercules' function inliner leaves many
-- such IIFEs behind; evaluating them with constant arguments recovers strings
-- and arithmetic without executing any input-side effect.
local function eval_iife(call, ctx)
    if call.tag ~= "call" or not call.func or call.func.tag ~= "paren" then return nil, false end
    local func = call.func.expression
    if not func or func.tag ~= "function" or func.vararg then return nil, false end
    local params = func.params or {}
    if #params ~= #(call.args or {}) then return nil, false end

    local local_env = { tables = ctx.tables, values = {}, explicit = {} }
    for i, param in ipairs(params) do
        if param == "..." then return nil, false end
        local value, ok = eval(call.args[i], ctx)
        if not ok then return nil, false end
        set_value(local_env, param, value)
    end

    for _, statement in ipairs(func.body or {}) do
        if statement.tag == "local" then
            for i, name in ipairs(statement.names or {}) do
                local value = nil
                if statement.values and statement.values[i] then
                    local ok
                    value, ok = eval(statement.values[i], local_env)
                    if not ok then return nil, false end
                end
                set_value(local_env, name, value)
            end
        elseif statement.tag == "assignment" and #(statement.targets or {}) == 1
            and #(statement.values or {}) == 1 and is_name(statement.targets[1]) then
            local value, ok = eval(statement.values[1], local_env)
            if not ok then return nil, false end
            set_value(local_env, statement.targets[1].name, value)
        elseif statement.tag == "return" then
            if #(statement.values or {}) == 0 then return nil, true end
            if #statement.values ~= 1 then return nil, false end
            return eval(statement.values[1], local_env)
        else
            return nil, false
        end
    end
    return nil, false
end

local function decoder_for_call(call, ctx)
    if not call or call.tag ~= "call" then return nil end
    local func = call.func
    if func.tag == "name" and ctx.decoders[func.name] then return true end
    if func.tag == "paren" and func.expression.tag == "function"
        and T.is_decoder_function(func.expression) then return true end
    return nil
end

local function fold_expression(n, ctx)
    if n.tag == "call" and decoder_for_call(n, ctx) and #(n.args or {}) >= 2 then
        local encoded, ok = eval(n.args[1], ctx)
        local offset, offset_ok = eval(n.args[2], ctx)
        if ok and offset_ok and type(encoded) == "string" and type(offset) == "number" then
            local decoded = T.decode_caesar(encoded, offset)
            if decoded ~= nil then
                ctx.stats.decoders = ctx.stats.decoders + 1
                return node("string", { value = decoded })
            end
        end
    end

    local value, ok = eval_iife(n, ctx)
    if ok then
        local literal = T.scalar_node(value)
        if literal then
            ctx.stats.iifes = ctx.stats.iifes + 1
            return literal
        end
    end

    if n.tag ~= "literal" and n.tag ~= "number" and n.tag ~= "string" and n.tag ~= "name" then
        local constant, constant_ok = eval(n, ctx)
        if constant_ok then
            local literal = T.scalar_node(constant)
            if literal then
                ctx.stats.folds = ctx.stats.folds + 1
                return literal
            end
        end
    end
    return n
end

local function map_expression(n, ctx)
    if type(n) ~= "table" or not n.tag then return n end
    local tag = n.tag
    if tag == "index" then
        n.object = map_expression(n.object, ctx)
        n.key = map_expression(n.key, ctx)
    elseif tag == "call" then
        n.func = map_expression(n.func, ctx)
        for i, arg in ipairs(n.args or {}) do n.args[i] = map_expression(arg, ctx) end
    elseif tag == "method_call" then
        n.object = map_expression(n.object, ctx)
        for i, arg in ipairs(n.args or {}) do n.args[i] = map_expression(arg, ctx) end
    elseif tag == "binary" then
        n.left = map_expression(n.left, ctx)
        n.right = map_expression(n.right, ctx)
    elseif tag == "unary" then
        n.operand = map_expression(n.operand, ctx)
    elseif tag == "paren" then
        n.expression = map_expression(n.expression, ctx)
    elseif tag == "table" then
        for _, field in ipairs(n.fields or {}) do
            if field.key then field.key = map_expression(field.key, ctx) end
            field.value = map_expression(field.value, ctx)
        end
    elseif tag == "function" then
        n.body = process_block(n.body or {}, ctx)
    end
    local folded = fold_expression(n, ctx)
    if folded ~= n then ctx.name_index_dirty = true end
    return folded
end

local function is_underscore_local(statement)
    return statement.tag == "local" and #(statement.names or {}) == 1
        and statement.names[1] == "_" and #(statement.values or {}) == 1
        and is_number(statement.values[1])
end

local function is_antitamper(statement)
    if statement.tag ~= "do" or #(statement.body or {}) == 0 then return false end
    local first = statement.body[1]
    return first.tag == "local" and first.names[1] == "_BFR" and first.names[2] == "_MFR"
end

local function is_garbage(statement)
    local tag = statement.tag
    if is_underscore_local(statement) then return true end
    if tag == "local_function" then
        return #(statement.func.body or {}) == 1 and is_underscore_local(statement.func.body[1])
    elseif tag == "if" and not statement.otherwise and #(statement.clauses or {}) == 1 then
        return #statement.clauses[1].body == 1 and is_underscore_local(statement.clauses[1].body[1])
    elseif tag == "while" then
        local body = statement.body or {}
        return #body >= 1 and is_underscore_local(body[1])
            and (#body == 1 or (#body == 2 and body[2].tag == "break"))
    elseif tag == "numeric_for" then
        return #(statement.body or {}) == 1 and is_underscore_local(statement.body[1])
    end
    return false
end

local function is_dynamic_wrapper(statement)
    if statement.tag ~= "do" or #(statement.body or {}) ~= 1 then return nil end
    local expression = statement.body[1]
    if expression.tag ~= "expression" or expression.expression.tag ~= "call" then return nil end
    local call = expression.expression
    if #(call.args or {}) ~= 0 or not call.func or call.func.tag ~= "paren" then return nil end
    local func = call.func.expression
    if func.tag ~= "function" or func.vararg or #(func.params or {}) ~= 0 then return nil end
    return func.body
end

local function is_outer_wrapper(statement)
    if statement.tag ~= "expression" or statement.expression.tag ~= "call" then return nil end
    local call = statement.expression
    if #(call.args or {}) ~= 0 or not call.func or call.func.tag ~= "paren" then return nil end
    local func = call.func.expression
    if func.tag ~= "function" or not func.vararg or #(func.params or {}) ~= 1 or func.params[1] ~= "..." then return nil end
    return func.body
end

local function control_declaration(statement, name, value)
    return statement.tag == "local" and #(statement.names or {}) == 1 and statement.names[1] == name
        and #(statement.values or {}) == 1 and is_number(statement.values[1], value)
end

local function thing_equality(n)
    return is_binary(n, "==") and is_name(n.left, "thing") and is_name(n.right, "thing2")
end

local function counter_condition(n)
    return is_binary(n, "<") and is_name(n.left, "counter") and is_number(n.right, 1)
end

local function increment(statement, name)
    if statement.tag ~= "assignment" or #statement.targets ~= 1 or #statement.values ~= 1
        or not is_name(statement.targets[1], name) then return false end
    local value = statement.values[1]
    return is_binary(value, "+") and is_name(value.left, name) and is_number(value.right, 1)
end

local function control_wrapper(body, index)
    if index + 3 > #body then return nil end
    if not control_declaration(body[index], "thing") or not control_declaration(body[index + 1], "thing2")
        or not control_declaration(body[index + 2], "counter", 0) then return nil end
    local loop = body[index + 3]
    if loop.tag ~= "while" or not is_binary(loop.condition, "and")
        or not thing_equality(loop.condition.left) or not counter_condition(loop.condition.right) then return nil end
    local statements = loop.body or {}
    if #statements < 3 or not increment(statements[1], "thing") or not increment(statements[2], "counter") then return nil end
    local branch = statements[3]
    if branch.tag ~= "if" or #(branch.clauses or {}) ~= 1 or not thing_equality(branch.clauses[1].condition)
        or not branch.otherwise or #branch.otherwise == 0 then return nil end
    local original = branch.otherwise[1]
    if original.tag ~= "do" then return nil end
    local consumed = 4
    -- The optional dummy counter is emitted by control_flow_obfuscator.
    if index + consumed + 1 <= #body and control_declaration(body[index + consumed], "dummy", 1)
        and body[index + consumed + 1].tag == "assignment" then consumed = consumed + 2 end
    return original.body, consumed
end

local function can_splice(body)
    for _, statement in ipairs(body or {}) do
        if statement.tag == "local" or statement.tag == "local_function" or statement.tag == "function_statement" then
            return false
        end
    end
    return true
end

local function append_all(destination, source)
    for _, statement in ipairs(source or {}) do destination[#destination + 1] = statement end
end

local function edge_garbage(statement)
    if statement.tag ~= "local" or #statement.names ~= 1 or #statement.values ~= 1 then return false end
    local name, value = statement.names[1], statement.values[1]
    return type(name) == "string" and name:match("^[a-z][a-z][a-z][a-z][a-z][a-z]$") ~= nil
        and is_number(value) and value.value >= 1 and value.value <= 100 and value.value % 1 == 0
end

local function unused_random_declaration(statement, ctx)
    if statement.tag ~= "local" or #statement.names ~= 1 or #statement.values ~= 1 then return false end
    local name, value = statement.names[1], statement.values[1]
    return type(name) == "string" and name:match("^[a-z][a-z][a-z][a-z][a-z][a-z]$") ~= nil
        and is_number(value) and value.value >= 1 and value.value <= 100 and value.value % 1 == 0
        and not contains_name(ctx.root_node, name)
end

local function unused_marked_function(statement, ctx)
    local name = ctx.decoder_nodes[statement] or ctx.helper_nodes[statement]
    if not name then return false end
    return not contains_name_except(ctx.root_node, name, statement, ctx)
end

local function clean_statements(body, ctx)
    local result = {}
    local changed = false
    local i = 1
    while i <= #body do
        local statement = body[i]
        if is_antitamper(statement) then
            changed = true
            i = i + 1
        elseif unused_marked_function(statement, ctx) then
            changed = true
            i = i + 1
        elseif statement._garbage or is_garbage(statement) or unused_random_declaration(statement, ctx) then
            changed = true
            i = i + 1
        elseif statement.tag == "local" and #(statement.names or {}) == 0 then
            changed = true
            i = i + 1
        else
            local dynamic = is_dynamic_wrapper(statement)
            local outer = ctx.root and is_outer_wrapper(statement)
            local control, consumed = control_wrapper(body, i)
            if dynamic then
                append_all(result, dynamic)
                changed = true
                i = i + 1
            elseif outer then
                append_all(result, outer)
                changed = true
                i = i + 1
            elseif control then
                append_all(result, control)
                changed = true
                i = i + consumed
            elseif statement.tag == "if" then
                local condition, ok = eval(statement.clauses[1].condition, ctx)
                if ok then
                    local selected
                    if T.truthy(condition) then selected = statement.clauses[1].body
                    else
                        selected = statement.otherwise or {}
                        for _, clause in ipairs(statement.clauses) do
                            -- Find the first constant-true later clause. Hercules
                            -- uses false dead branches, so usually this is empty.
                            local clause_value, clause_ok = eval(clause.condition, ctx)
                            if clause_ok and T.truthy(clause_value) then selected = clause.body; break end
                        end
                    end
                    if #selected == 0 then
                        -- Remove the constant-if entirely.
                    elseif can_splice(selected) then
                        append_all(result, selected)
                    else
                        result[#result + 1] = node("do", { body = selected })
                    end
                    changed = true
                    i = i + 1
                else
                    result[#result + 1] = statement
                    i = i + 1
                end
            elseif statement.tag == "while" then
                local condition, ok = eval(statement.condition, ctx)
                if ok and not T.truthy(condition) then
                    changed = true
                else
                    result[#result + 1] = statement
                end
                i = i + 1
            elseif statement.tag == "local" and ctx.char_nodes[statement]
                and not contains_name(ctx.root_node, statement.names[1]) then
                changed = true
                i = i + 1
            else
                result[#result + 1] = statement
                i = i + 1
            end
        end
    end

    if ctx.root then
        while #result > 0 and edge_garbage(result[1]) do table.remove(result, 1); changed = true end
        while #result > 0 and edge_garbage(result[#result]) do table.remove(result); changed = true end
    end
    return result, changed
end

function process_statement(statement, ctx)
    -- Mark injected garbage before simplifying its body; otherwise removing
    -- the body's `local _ = N` would make the outer garbage node look empty.
    if is_garbage(statement) then statement._garbage = true end
    local tag = statement.tag
    if tag == "local" then
        for i, value in ipairs(statement.values or {}) do statement.values[i] = map_expression(value, ctx) end
    elseif tag == "local_function" then
        statement.func.body = process_block(statement.func.body or {}, ctx)
    elseif tag == "function_statement" then
        statement.target = map_expression(statement.target, ctx)
        statement.func.body = process_block(statement.func.body or {}, ctx)
    elseif tag == "if" then
        for _, clause in ipairs(statement.clauses or {}) do
            clause.condition = map_expression(clause.condition, ctx)
            clause.body = process_block(clause.body or {}, ctx)
        end
        if statement.otherwise then statement.otherwise = process_block(statement.otherwise, ctx) end
    elseif tag == "while" then
        statement.condition = map_expression(statement.condition, ctx)
        statement.body = process_block(statement.body or {}, ctx)
    elseif tag == "repeat" then
        statement.body = process_block(statement.body or {}, ctx)
        statement.condition = map_expression(statement.condition, ctx)
    elseif tag == "numeric_for" then
        statement.initial = map_expression(statement.initial, ctx)
        statement.limit = map_expression(statement.limit, ctx)
        if statement.step then statement.step = map_expression(statement.step, ctx) end
        statement.body = process_block(statement.body or {}, ctx)
    elseif tag == "generic_for" then
        for i, value in ipairs(statement.values or {}) do statement.values[i] = map_expression(value, ctx) end
        statement.body = process_block(statement.body or {}, ctx)
    elseif tag == "do" then
        statement.body = process_block(statement.body or {}, ctx)
    elseif tag == "return" then
        for i, value in ipairs(statement.values or {}) do statement.values[i] = map_expression(value, ctx) end
    elseif tag == "assignment" then
        for i, target in ipairs(statement.targets or {}) do statement.targets[i] = map_expression(target, ctx) end
        for i, value in ipairs(statement.values or {}) do statement.values[i] = map_expression(value, ctx) end
    elseif tag == "expression" then
        statement.expression = map_expression(statement.expression, ctx)
    end
    return statement
end

function process_block(body, ctx)
    local is_root_body = body == ctx.root_node.body
    for _ = 1, 12 do
        local changed = false
        for i, statement in ipairs(body) do body[i] = process_statement(statement, ctx) end
        local cleaned, statement_changed = clean_statements(body, ctx)
        body = cleaned
        if is_root_body then ctx.root_node.body = body end
        if statement_changed then changed = true end
        -- A new array with the same statements does not change name ancestry.
        -- The caller attaches changed arrays when process_block returns; lazy
        -- rebuilding therefore preserves the original walk's view at lookup.
        if statement_changed then ctx.name_index_dirty = true end
        if not changed then break end
    end
    return body
end

function Passes.simplify(root)
    local env = { tables = {}, values = {}, explicit = {}, char_nodes = {}, char_declarations = {}, decoders = {} }
    T.collect_char_tables(root, env)
    local aliases, remove = T.collect_aliases(root)
    T.restore_aliases(root, aliases, remove)
    T.collect_decoders(root, env)
    local ctx = {
        tables = env.tables,
        char_nodes = env.char_nodes,
        decoders = env.decoders,
        decoder_nodes = env.decoder_nodes,
        helper_nodes = env.helper_nodes,
        values = {}, explicit = {},
        root_node = root,
        root = true,
        stats = { folds = 0, decoders = 0, iifes = 0 },
    }
    root.body = process_block(root.body or {}, ctx)
    return root, ctx.stats
end

function Passes.strip_input(source)
    -- The CLI prepends this fixed compatibility block before the pipeline
    -- output. It is not part of the user's program.
    local marker = "-- Lua 5.3+ / Luau compatibility polyfills"
    if source:sub(1, #marker) == marker then
        local last = "if not loadstring then loadstring = function(s) return load(s) end end"
        local finish = source:find(last, 1, true)
        if finish then
            finish = finish + #last - 1
            if source:sub(finish + 1, finish + 1) == "\r" then finish = finish + 1 end
            if source:sub(finish + 1, finish + 1) == "\n" then finish = finish + 1 end
            if source:sub(finish + 1, finish + 1) == "\n" then finish = finish + 1 end
            source = source:sub(finish + 1)
        end
    end
    -- Default watermark, when using Pipeline directly rather than the CLI.
    source = source:gsub("^%-%-%[Obfuscated by Hercules[^\n]*\n?", "", 1)
    return source
end

return Passes

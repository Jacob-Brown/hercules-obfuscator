-- Semantic deobfuscation passes for Hercules' source-level transformations.

local Ast = require("deobfuscator/ast")

local Transform = {}
local is_decoder_function

local function node(tag, fields)
    local n = { tag = tag }
    for k, v in pairs(fields or {}) do n[k] = v end
    return n
end

local function is_name(n, name)
    return type(n) == "table" and n.tag == "name" and (name == nil or n.name == name)
end

local function is_number(n, value)
    return type(n) == "table" and n.tag == "number" and (value == nil or n.value == value)
end

local function is_string(n, value)
    return type(n) == "table" and n.tag == "string" and (value == nil or n.value == value)
end

local function is_binary(n, op)
    return type(n) == "table" and n.tag == "binary" and n.operator == op
end

local function walk(value, callback, seen)
    if type(value) ~= "table" then return end
    seen = seen or {}
    if seen[value] then return end
    seen[value] = true
    if value.tag then callback(value) end
    for _, child in pairs(value) do
        if type(child) == "table" then walk(child, callback, seen) end
    end
end

local function walk_blocks(value, callback, seen)
    if type(value) ~= "table" then return end
    seen = seen or {}
    if seen[value] then return end
    seen[value] = true
    -- Function and control-flow bodies are plain statement arrays; only the
    -- root has an explicit `block` tag. Recognize arrays by their children so
    -- aliases in nested do/function/if bodies are found too.
    if not value.tag and #value > 0 then
        local statement_array = true
        for i = 1, #value do
            if type(value[i]) ~= "table" or type(value[i].tag) ~= "string" then
                statement_array = false
                break
            end
        end
        if statement_array then callback(value) end
    end
    for _, child in pairs(value) do
        if type(child) == "table" then walk_blocks(child, callback, seen) end
    end
end

local BUILTIN_PATHS = {}
for path in ([[
assert collectgarbage dofile error ipairs next pairs pcall print rawequal rawget rawlen rawset
select tonumber tostring type unpack xpcall
math.abs math.acos math.asin math.atan math.ceil math.cos math.deg math.exp math.floor math.fmod
math.huge math.log math.max math.min math.modf math.pi math.pow math.rad math.random math.randomseed
math.sin math.sqrt math.tan
string.byte string.char string.dump string.find string.format string.gmatch string.gsub string.len
string.lower string.match string.rep string.reverse string.sub string.upper
table.concat table.insert table.remove table.sort table.pack table.unpack
os.clock os.date os.difftime os.execute os.exit os.getenv os.remove os.rename os.setlocale os.time os.tmpname
]]):gmatch("%S+") do BUILTIN_PATHS[path] = true end

local function path_node(path)
    local first, rest = path:match("^([^.]+)(.*)$")
    local result = node("name", { name = first })
    for part in rest:gmatch("%.([^.]+)") do
        result = node("index", {
            object = result,
            key = node("string", { value = part }),
        })
    end
    return result
end

local function truthy(value)
    return value ~= nil and value ~= false
end

local function scalar_node(value)
    local t = type(value)
    if t == "nil" then return node("literal", { value = nil }) end
    if t == "boolean" then return node("literal", { value = value }) end
    if t == "number" then return node("number", { value = value }) end
    if t == "string" then return node("string", { value = value }) end
    return nil
end

local function safe_call(fn, ...)
    local result = table.pack(pcall(fn, ...))
    if not result[1] then return nil, false end
    return result[2], true
end

local PURE_FUNCTIONS = {
    ["string.char"] = string.char,
    ["string.byte"] = string.byte,
    ["string.sub"] = string.sub,
    ["string.len"] = string.len,
    ["string.upper"] = string.upper,
    ["string.lower"] = string.lower,
    ["string.reverse"] = string.reverse,
    ["string.rep"] = string.rep,
    ["string.format"] = string.format,
    ["table.concat"] = table.concat,
    ["math.floor"] = math.floor,
    ["math.ceil"] = math.ceil,
    ["math.abs"] = math.abs,
    ["math.min"] = math.min,
    ["math.max"] = math.max,
    ["math.fmod"] = math.fmod,
    ["math.sqrt"] = math.sqrt,
    ["tonumber"] = tonumber,
    ["tostring"] = tostring,
    ["type"] = type,
}

local PURE_METHODS = {
    byte = string.byte, sub = string.sub, len = string.len,
    upper = string.upper, lower = string.lower, reverse = string.reverse,
    rep = string.rep, format = string.format,
}

local function eval_binary(op, left, right)
    local ok, value = pcall(function()
        if op == "+" then return left + right
        elseif op == "-" then return left - right
        elseif op == "*" then return left * right
        elseif op == "/" then return left / right
        elseif op == "//" then return left // right
        elseif op == "%" then return left % right
        elseif op == "^" then return left ^ right
        elseif op == ".." then return tostring(left) .. tostring(right)
        elseif op == "==" then return left == right
        elseif op == "~=" then return left ~= right
        elseif op == "<" then return left < right
        elseif op == ">" then return left > right
        elseif op == "<=" then return left <= right
        elseif op == ">=" then return left >= right
        elseif op == "&" then return left & right
        elseif op == "|" then return left | right
        elseif op == "~" then return left ~ right
        elseif op == "<<" then return left << right
        elseif op == ">>" then return left >> right
        end
        return nil
    end)
    if ok then return value, true end
    return nil, false
end

local function eval_unary(op, value)
    local ok, result = pcall(function()
        if op == "not" then return not truthy(value)
        elseif op == "-" then return -value
        elseif op == "#" then return #value
        elseif op == "~" then return ~value
        end
        return nil
    end)
    if ok then return result, true end
    return nil, false
end

-- Evaluate only expressions whose operands are known constants. In particular,
-- this never executes a call found in the input program.
local function eval_const(n, env)
    if type(n) ~= "table" then return nil, false end
    local tag = n.tag
    if tag == "literal" then return n.value, true end
    if tag == "number" or tag == "string" then return n.value, true end
    if tag == "paren" then return eval_const(n.expression, env) end
    if tag == "name" then
        if env and env.tables and env.tables[n.name] then return env.tables[n.name], true end
        if env and env.values and env.values[n.name] ~= nil then return env.values[n.name], true end
        if env and env.values and env.explicit and env.explicit[n.name] then
            return nil, true
        end
        return nil, false
    end
    if tag == "index" then
        local object, ok = eval_const(n.object, env)
        if not ok or type(object) ~= "table" then return nil, false end
        local key, key_ok = eval_const(n.key, env)
        if not key_ok then return nil, false end
        local value = object[key]
        if value == nil then return nil, false end
        return value, true
    end
    if tag == "unary" then
        local value, ok = eval_const(n.operand, env)
        if not ok then return nil, false end
        return eval_unary(n.operator, value)
    end
    if tag == "binary" then
        if n.operator == "and" then
            local left, ok = eval_const(n.left, env)
            if not ok then return nil, false end
            if not truthy(left) then return left, true end
            return eval_const(n.right, env)
        elseif n.operator == "or" then
            local left, ok = eval_const(n.left, env)
            if not ok then return nil, false end
            if truthy(left) then return left, true end
            return eval_const(n.right, env)
        end
        local left, lok = eval_const(n.left, env)
        local right, rok = eval_const(n.right, env)
        if not lok or not rok then return nil, false end
        return eval_binary(n.operator, left, right)
    end
    if tag == "call" then
        local path = Ast.name_path(n.func)
        local fn = path and PURE_FUNCTIONS[path]
        if not fn then return nil, false end
        local args = {}
        for _, arg in ipairs(n.args or {}) do
            local value, ok = eval_const(arg, env)
            if not ok then return nil, false end
            args[#args + 1] = value
        end
        return safe_call(fn, table.unpack(args))
    end
    if tag == "method_call" then
        local object, ok = eval_const(n.object, env)
        if not ok or type(object) ~= "string" then return nil, false end
        local fn = PURE_METHODS[n.method]
        if not fn then return nil, false end
        local args = { object }
        for _, arg in ipairs(n.args or {}) do
            local value, arg_ok = eval_const(arg, env)
            if not arg_ok then return nil, false end
            args[#args + 1] = value
        end
        return safe_call(fn, table.unpack(args))
    end
    return nil, false
end

local function collect_char_tables(root, env)
    walk(root, function(n)
        if n.tag == "local" and #(n.names or {}) == 1 and #(n.values or {}) == 1 and n.values[1].tag == "table" then
            local name = n.names[1]
            local fields = n.values[1].fields or {}
            local values = {}
            local valid = #fields > 0
            for _, field in ipairs(fields) do
                if field.kind ~= "computed" or not is_number(field.key) or not is_string(field.value) then
                    valid = false
                    break
                end
                local char_value = field.value.value
                local escaped_byte = char_value:match("^\\(%d%d%d)$")
                if escaped_byte then char_value = string.char(tonumber(escaped_byte)) end
                values[field.key.value] = char_value
            end
            if valid then
                env.tables[name] = values
                env.char_declarations[name] = n
                env.char_nodes[n] = true
            end
        end
    end)
end

local function is_valid_function(func)
    if type(func) ~= "table" or func.tag ~= "function" then return false end
    local seen = {}
    for _, byte in ipairs({48, 57, 65, 90, 97, 122}) do seen[byte] = false end
    walk(func.body, function(n)
        if n.tag == "number" and seen[n.value] ~= nil then seen[n.value] = true end
    end)
    for _, value in pairs(seen) do if not value then return false end end
    return true
end

local function collect_decoders(root, env)
    env.decoder_nodes = env.decoder_nodes or {}
    env.helper_nodes = env.helper_nodes or {}
    walk(root, function(n)
        if n.tag == "local_function" and n.func then
            if is_decoder_function(n.func) then
                env.decoders[n.name] = true
                env.decoder_nodes[n] = n.name
            elseif is_valid_function(n.func) then
                env.helper_nodes[n] = n.name
            end
        elseif n.tag == "local" and #(n.names or {}) == 1 and #(n.values or {}) == 1 and n.values[1].tag == "function" then
            if is_decoder_function(n.values[1]) then
                env.decoders[n.names[1]] = true
                env.decoder_nodes[n] = n.names[1]
            elseif is_valid_function(n.values[1]) then
                env.helper_nodes[n] = n.names[1]
            end
        elseif n.tag == "assignment" and #(n.targets or {}) == 1 and #(n.values or {}) == 1 and n.values[1].tag == "function" then
            if is_decoder_function(n.values[1]) and is_name(n.targets[1]) then
                env.decoders[n.targets[1].name] = true
                env.decoder_nodes[n] = n.targets[1].name
            elseif is_valid_function(n.values[1]) and is_name(n.targets[1]) then
                env.helper_nodes[n] = n.targets[1].name
            end
        end
    end)
end

local function function_has_path(body, path)
    local found = false
    walk(body, function(n)
        if n.tag == "call" and Ast.name_path(n.func) == path then found = true end
        if n.tag == "method_call" then found = found end
    end)
    return found
end

is_decoder_function = function(func)
    if type(func) ~= "table" or func.tag ~= "function" then return false end
    local mod10, mod26, char_call, concat_call = false, false, false, false
    walk(func.body, function(n)
        if is_binary(n, "%") and is_number(n.right) then
            if n.right.value == 10 then mod10 = true end
            if n.right.value == 26 then mod26 = true end
        end
        if n.tag == "call" then
            local path = Ast.name_path(n.func)
            if path == "string.char" then char_call = true end
            if path == "table.concat" then concat_call = true end
        end
    end)
    return mod10 and mod26 and char_call and concat_call
end

local function decode_caesar(value, offset)
    if type(value) ~= "string" or type(offset) ~= "number" then return nil end
    local out = {}
    local i = 1
    while i <= #value do
        local byte = value:byte(i)
        if byte >= 48 and byte <= 57 then
            out[#out + 1] = string.char((byte - 48 - offset) % 10 + 48)
            i = i + 1
        elseif byte >= 65 and byte <= 90 then
            out[#out + 1] = string.char((byte - 65 - offset) % 26 + 65)
            i = i + 1
        elseif byte >= 97 and byte <= 122 then
            out[#out + 1] = string.char((byte - 97 - offset) % 26 + 97)
            i = i + 1
        else
            out[#out + 1] = string.char(byte)
            i = i + 1
        end
    end
    return table.concat(out)
end

local function collect_aliases(root)
    local aliases, remove = {}, {}
    walk_blocks(root, function(body)
        for i = 1, #body do
            local declaration = body[i]
            if declaration.tag == "local" and #(declaration.values or {}) == 0 then
                local declared = {}
                for _, name in ipairs(declaration.names or {}) do declared[name] = true end
                local j = i + 1
                while j <= #body do
                    local assignment = body[j]
                    if assignment.tag ~= "assignment" or #(assignment.targets or {}) ~= 1 or #(assignment.values or {}) ~= 1
                        or not is_name(assignment.targets[1]) or not declared[assignment.targets[1].name] then break end
                    local path = Ast.name_path(assignment.values[1])
                    if not path or not BUILTIN_PATHS[path] then break end
                    aliases[assignment.targets[1].name] = path
                    remove[assignment] = true
                    declared[assignment.targets[1].name] = nil
                    j = j + 1
                end
                if j > i + 1 then declaration._alias_declaration = true end
            end
        end
    end)
    return aliases, remove
end

local function restore_aliases(root, aliases, remove)
    if not next(aliases) then return end

    local function statement_array(value)
        if value.tag or #value == 0 then return false end
        for i = 1, #value do
            if type(value[i]) ~= "table" or type(value[i].tag) ~= "string" then return false end
        end
        return true
    end

    local function filter_array(array)
        local result = {}
        for _, statement in ipairs(array) do
            if not remove[statement] and not statement._remove then
                if statement.tag == "local" and statement._alias_declaration then
                    local names = {}
                    for _, name in ipairs(statement.names or {}) do
                        if not aliases[name] then names[#names + 1] = name end
                    end
                    statement.names = names
                    if #names == 0 then statement._remove = true end
                end
                if not statement._remove then result[#result + 1] = statement end
            end
        end
        for i = #array, 1, -1 do array[i] = nil end
        for i, statement in ipairs(result) do array[i] = statement end
    end

    local function replace(value, seen)
        if type(value) ~= "table" then return value end
        seen = seen or {}
        if seen[value] then return value end
        seen[value] = true
        if value.tag == "name" and aliases[value.name] then
            return path_node(aliases[value.name])
        end
        if value.tag == "block" and type(value.body) == "table" then
            filter_array(value.body)
        elseif statement_array(value) then
            filter_array(value)
        end
        for key, child in pairs(value) do
            if key ~= "tag" and type(child) == "table" then
                value[key] = replace(child, seen)
            end
        end
        return value
    end
    replace(root)
end

Transform.walk = walk
Transform.walk_blocks = walk_blocks
Transform.eval_const = eval_const
Transform.collect_char_tables = collect_char_tables
Transform.collect_decoders = collect_decoders
Transform.collect_aliases = collect_aliases
Transform.restore_aliases = restore_aliases
Transform.is_decoder_function = is_decoder_function
Transform.decode_caesar = decode_caesar
Transform.path_node = path_node
Transform.scalar_node = scalar_node
Transform.is_name = is_name
Transform.is_number = is_number
Transform.is_string = is_string
Transform.is_binary = is_binary
Transform.truthy = truthy
Transform.node = node
Transform.BUILTIN_PATHS = BUILTIN_PATHS

return Transform

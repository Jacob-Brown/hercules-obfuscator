-- Cleanup for straight-line VM output.  The VM decompiler deliberately keeps
-- a goto-based fallback for arbitrary control flow; this pass makes the common
-- straight-line case much closer to the source that produced it.

local Transform = require("deobfuscator/transform")

local Cleanup = {}

local function node(tag, fields)
    local n = { tag = tag }
    for k, v in pairs(fields or {}) do n[k] = v end
    return n
end

local function name(value) return node("name", { name = value }) end
local function number(value) return node("number", { value = value }) end
local function string_node(value) return node("string", { value = value }) end
local function assign(targets, values) return node("assignment", { targets = targets, values = values, operator = "=" }) end

local function is_name(n, value)
    return type(n) == "table" and n.tag == "name" and (value == nil or n.name == value)
end

local function is_scalar(n)
    return type(n) == "table" and (n.tag == "literal" or n.tag == "number" or n.tag == "string")
end

local function is_inline(n)
    return is_scalar(n) or (type(n) == "table" and n.tag == "name")
end

local function scalar_node(value)
    local t = type(value)
    if t == "nil" then return node("literal", { value = nil }) end
    if t == "boolean" then return node("literal", { value = value }) end
    if t == "number" then return node("number", { value = value }) end
    if t == "string" then return string_node(value) end
    return nil
end

-- Evaluate only constant expressions and the small pure function set already
-- used by the source passes.  In particular, this never evaluates an arbitrary
-- call found in the input program.
local function fold(n)
    if type(n) ~= "table" or not n.tag then return n end
    local ok, result, success = pcall(function() return Transform.eval_const(n, {}) end)
    if ok and success then
        local replacement = scalar_node(result)
        if replacement then return replacement end
    end
    return n
end

local function normalize_table_fields(n)
    if type(n) ~= "table" or n.tag ~= "table" or n.preserve_order then return end
    local fields = n.fields or {}
    -- Numeric array fields are easier to read and let the existing source
    -- passes recognize ordinary table constructors.
    local numeric = {}
    local other = {}
    for _, field in ipairs(fields) do
        if field.kind == "computed" and field.key and field.key.tag == "number"
            and field.key.value % 1 == 0 and field.key.value >= 1 then
            numeric[field.key.value] = field.value
        else
            other[#other + 1] = field
        end
    end
    local keys = {}
    for key in pairs(numeric) do keys[#keys + 1] = key end
    table.sort(keys)
    local contiguous = #keys > 0
    for i, key in ipairs(keys) do if key ~= i then contiguous = false; break end end
    if contiguous and #other == 0 then
        n.fields = {}
        for _, key in ipairs(keys) do
            n.fields[#n.fields + 1] = { kind = "array", value = numeric[key] }
        end
    end
    -- Otherwise retain the original field order: computed keys and values may
    -- have side effects, and reordering a table constructor changes semantics.
end

local function optimize(statements, local_names)
    local pending = {} -- register name -> table constructor not yet materialized
    local env = {}     -- register name -> immutable scalar/name expression
    local out = {}
    local local_set = {}
    for _, n in ipairs(local_names or {}) do local_set[n] = true end

    local function emit(statement) out[#out + 1] = statement end

    local function invalidate_aliases(target)
        for n, value in pairs(env) do
            if value.tag == "name" and value.name == target then env[n] = nil end
        end
    end

    local function materialize(n)
        local table_node = pending[n]
        if not table_node then return end
        pending[n] = nil
        normalize_table_fields(table_node)
        emit(assign({ name(n) }, { table_node }))
        env[n] = nil
        invalidate_aliases(n)
    end

    local function read_name(n)
        if pending[n] then materialize(n) end
        if env[n] then return env[n] end
        return name(n)
    end

    local function materialize_all()
        local names = {}
        for n in pairs(pending) do names[#names + 1] = n end
        table.sort(names)
        for _, n in ipairs(names) do materialize(n) end
    end

    local function normalize(n)
        if type(n) ~= "table" or not n.tag then return n end
        local tag = n.tag
        if tag == "name" then
            -- Snapshot locals are values captured at a particular VM
            -- instruction.  Propagating their aliases would move that capture
            -- to a later register write.
            if type(n.name) == "string" and n.name:match("^__table_snapshot_") then return n end
            return read_name(n.name)
        end
        if tag == "function" then
            -- A closure captures its parent registers.  Materialize any pending
            -- table before creating it, since the old table-construction
            -- statements have intentionally been deferred.
            materialize_all()
            return n
        end
        if tag == "table" then
            for _, field in ipairs(n.fields or {}) do
                if field.key then field.key = normalize(field.key) end
                field.value = normalize(field.value)
            end
            normalize_table_fields(n)
            return n
        end
        local fields = {
            expression = "expression", operand = "operand", left = "left", right = "right",
            object = "object", key = "key", func = "func",
        }
        for field, key in pairs(fields) do
            if n[key] then n[key] = normalize(n[key]) end
        end
        for _, key in ipairs({ "args", "values" }) do
            if n[key] then
                for i, child in ipairs(n[key]) do n[key][i] = normalize(child) end
            end
        end
        return fold(n)
    end

    local function normalize_target(target)
        if type(target) ~= "table" or not target.tag then return target end
        if target.tag == "index" then
            target.object = normalize(target.object)
            target.key = normalize(target.key)
        end
        return target
    end

    local function contains_call(value)
        local found = false
        Transform.walk(value, function(n)
            if n.tag == "call" or n.tag == "method_call" then found = true end
        end)
        return found
    end

    local function pending_uses_register(target)
        for _, table_node in pairs(pending) do
            local used = false
            Transform.walk(table_node, function(n)
                if n.tag == "name" and n.name == target then used = true end
            end)
            if used then return true end
        end
        return false
    end

    local function process_assignment(statement)
        local targets, values = statement.targets or {}, statement.values or {}
        -- A deferred constructor captures its fields when it is materialized.
        -- Flush it only when overwriting a register referenced by that
        -- constructor; unrelated writes must not destroy alias information.
        for _, target in ipairs(targets) do
            if target.tag == "name" and pending_uses_register(target.name) then
                materialize_all()
                break
            end
        end
        if #targets == 1 and targets[1].tag == "name" then
            local target = targets[1].name
            local value = values[1]
            -- An overwrite makes an unobserved pending table dead.  If the new
            -- value reads that table, normalize() will materialize it first.
            if value and value.tag == "table" then
                pending[target] = nil
                env[target] = nil
                pending[target] = value
                return
            end
            if pending[target] and value and value.tag == "name" and value.name == target then
                materialize(target)
            end
            value = normalize(value)
            if pending[target] then pending[target] = nil end
            -- A call can mutate any captured register/upvalue.  This branch
            -- handles single-result calls too; the multi-target path already
            -- invalidates the whole environment below.
            if contains_call(value) then
                for n in pairs(env) do env[n] = nil end
            end
            emit(assign({ name(target) }, { value }))
            invalidate_aliases(target)
            if is_inline(value) then env[target] = value else env[target] = nil end
            return
        end

        if #targets == 1 and targets[1].tag == "index"
            and targets[1].object.tag == "name" and pending[targets[1].object.name] then
            local object_name = targets[1].object.name
            local key = normalize(targets[1].key)
            local value = normalize(values[1])
            -- Reading the table as a value may have materialized it already.
            if pending[object_name] then
                local fields = pending[object_name].fields
                fields[#fields + 1] = { kind = "computed", key = key, value = value }
                return
            end
            emit(assign({ node("index", { object = name(object_name), key = key }) }, { value }))
            return
        end

        for i, target in ipairs(targets) do targets[i] = normalize_target(target) end
        for i, value in ipairs(values) do values[i] = normalize(value) end
        -- Calls and table/global writes invalidate propagated register values.
        for target in pairs(env) do env[target] = nil end
        emit(statement)
    end

    local function process_statement(statement)
        if statement.tag == "local" then
            if #(statement.values or {}) == 0 then
                for _, n in ipairs(statement.names or {}) do env[n] = nil end
                emit(statement)
                return
            end
            -- The VM compiler emits declarations separately, but accept valued
            -- declarations as well for callers of this cleanup module.
            local targets = {}
            for _, n in ipairs(statement.names) do targets[#targets + 1] = name(n) end
            process_assignment(assign(targets, statement.values))
            return
        elseif statement.tag == "assignment" then
            process_assignment(statement)
        elseif statement.tag == "expression" then
            statement.expression = normalize(statement.expression)
            for n in pairs(env) do env[n] = nil end
            emit(statement)
        elseif statement.tag == "return" then
            for i, value in ipairs(statement.values or {}) do
                statement.values[i] = normalize(value)
            end
            emit(statement)
        elseif statement.tag == "do" and #(statement.body or {}) == 1
            and statement.body[1].tag == "return" then
            local ret = statement.body[1]
            for i, value in ipairs(ret.values or {}) do ret.values[i] = normalize(value) end
            emit(statement)
        else
            -- This pass is intended for linear functions.  Preserve an
            -- unexpected construct rather than risking its semantics.
            materialize_all()
            emit(statement)
        end
    end

    for _, statement in ipairs(statements or {}) do process_statement(statement) end
    -- Pending constructors were never observed, so they are dead and can be
    -- omitted.  Any observed constructor was emitted by materialize().

    -- Backward liveness pruning for the now-linear statement list.
    local live = {}
    local function add_reads(n)
        if type(n) ~= "table" then return end
        if n.tag == "name" then live[n.name] = true end
        for key, child in pairs(n) do
            if key ~= "tag" and key ~= "name" then
                if type(child) == "table" then
                    if child.tag then add_reads(child)
                    else for _, item in ipairs(child) do if type(item) == "table" then add_reads(item) end end end
                end
            end
        end
    end

    local function removable(n)
        if type(n) ~= "table" or not n.tag then return false end
        if n.tag == "literal" or n.tag == "number" or n.tag == "string" or n.tag == "name" then return true end
        if n.tag == "function" then return true end
        if n.tag == "table" then
            for _, field in ipairs(n.fields or {}) do
                if (field.key and not removable(field.key)) or not removable(field.value) then return false end
            end
            return true
        end
        if n.tag == "paren" then return removable(n.expression) end
        local ok, result, success = pcall(function() return Transform.eval_const(n, {}) end)
        if ok and success then return scalar_node(result) ~= nil or result == nil end
        return false
    end

    local function prune(list)
        local result = {}
        for i = #list, 1, -1 do
            local statement = list[i]
            if statement.tag == "assignment" then
                local targets, values = statement.targets or {}, statement.values or {}
                local all_local = #targets > 0
                local any_live = false
                for _, target in ipairs(targets) do
                    if target.tag ~= "name" or not local_set[target.name] then all_local = false end
                    if target.tag == "name" and live[target.name] then any_live = true end
                end
                local can_drop = all_local and not any_live
                for _, value in ipairs(values) do if not removable(value) then can_drop = false end end
                if can_drop then
                    -- The assignment has no observable effect and no later use.
                else
                    result[#result + 1] = statement
                    for _, target in ipairs(targets) do
                        if target.tag == "name" then
                            live[target.name] = nil
                        else
                            -- An indexed target reads its object and key even
                            -- though the target itself is a write.
                            add_reads(target)
                        end
                    end
                    for _, value in ipairs(values) do add_reads(value) end
                end
            elseif statement.tag == "local" and #(statement.values or {}) == 0 then
                result[#result + 1] = statement
                for _, n in ipairs(statement.names or {}) do live[n] = nil end
            elseif statement.tag == "do" and #(statement.body or {}) == 1
                and statement.body[1].tag == "return" then
                result[#result + 1] = statement
                add_reads(statement.body[1])
            else
                result[#result + 1] = statement
                add_reads(statement)
            end
        end
        for i = 1, #result do list[i] = result[#result - i + 1] end
        for i = #list, #result + 1, -1 do list[i] = nil end
    end
    prune(out)

    -- Remove declarations that no longer occur in any remaining statement.
    local mentioned = {}
    local function mention(n)
        if type(n) ~= "table" then return end
        if n.tag == "name" then mentioned[n.name] = true end
        if n.tag == "assignment" then
            for _, target in ipairs(n.targets or {}) do
                if target.tag == "name" then mentioned[target.name] = true end
            end
        end
        for key, child in pairs(n) do
            if key ~= "tag" and key ~= "name" and type(child) == "table" then
                if child.tag then mention(child)
                else for _, item in ipairs(child) do if type(item) == "table" then mention(item) end end end
            end
        end
    end
    for _, statement in ipairs(out) do mention(statement) end
    local compact = {}
    for i = 1, #out do
        local statement = out[i]
        if statement.tag == "local" and #(statement.values or {}) == 0 then
            local names = {}
            for _, n in ipairs(statement.names or {}) do
                if mentioned[n] then names[#names + 1] = n end
            end
            if #names > 0 then
                statement.names = names
                compact[#compact + 1] = statement
            end
        else
            compact[#compact + 1] = statement
        end
    end
    return compact
end

-- StringToExpressions represents non-printable characters in its character
-- table as textual decimal escapes (for example, the four characters "\\010").
-- The source passes recognize this representation; VM constants need the same
-- treatment.  Restrict the conversion to numeric table entries so an ordinary
-- string containing a backslash and digits is not changed elsewhere.
local function decimal_escape(n)
    if type(n) ~= "table" or n.tag ~= "string" or type(n.value) ~= "string" then return nil end
    local digits = n.value:match("^\\(%d%d%d)$")
    if not digits then return nil end
    local byte = tonumber(digits)
    if not byte or byte > 255 then return nil end
    return string.char(byte)
end

local function normalize_character_escapes(value)
    if type(value) ~= "table" then return end
    if value.tag == "assignment" and #(value.targets or {}) == 1 and #(value.values or {}) == 1 then
        local target = value.targets[1]
        if target.tag == "index" and target.key.tag == "number"
            and target.key.value % 1 == 0 then
            local decoded = decimal_escape(value.values[1])
            if decoded then value.values[1] = string_node(decoded) end
        end
    elseif value.tag == "table" then
        for _, field in ipairs(value.fields or {}) do
            if field.kind == "computed" and field.key and field.key.tag == "number"
                and field.key.value % 1 == 0 then
                local decoded = decimal_escape(field.value)
                if decoded then field.value = string_node(decoded) end
            end
        end
    end
    for key, child in pairs(value) do
        if key ~= "tag" then
            if type(child) == "table" then
                if child.tag then normalize_character_escapes(child)
                else
                    for _, item in ipairs(child) do
                        if type(item) == "table" then normalize_character_escapes(item) end
                    end
                end
            end
        end
    end
end

function Cleanup.optimize(statements, local_names)
    return optimize(statements, local_names)
end

Cleanup.normalize_character_escapes = normalize_character_escapes
Cleanup.is_inline = is_inline
Cleanup.fold = fold
Cleanup.normalize_table_fields = normalize_table_fields

return Cleanup

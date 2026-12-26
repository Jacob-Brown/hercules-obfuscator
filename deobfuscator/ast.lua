-- AST utilities and a deterministic Lua pretty-printer.

local Ast = {}

local BIN_PRIORITY = {
    ["or"] = 1, ["and"] = 2,
    ["=="] = 3, ["~="] = 3, ["<"] = 3, [">"] = 3, ["<="] = 3, [">="] = 3,
    ["|"] = 4, ["~"] = 5, ["&"] = 6, ["<<"] = 7, [">>"] = 7,
    [".."] = 8, ["+"] = 9, ["-"] = 9,
    ["*"] = 10, ["/"] = 10, ["//"] = 10, ["%"] = 10, ["^"] = 12,
}

local RIGHT_ASSOC = { [".."] = true, ["^"] = true }

local function quote_string(value)
    local out = { '"' }
    for i = 1, #value do
        local b = value:byte(i)
        local c = value:sub(i, i)
        if c == '"' then out[#out + 1] = '\\"'
        elseif c == "\\" then out[#out + 1] = "\\\\"
        elseif b == 10 then out[#out + 1] = "\\n"
        elseif b == 13 then out[#out + 1] = "\\r"
        elseif b == 9 then out[#out + 1] = "\\t"
        elseif b == 7 then out[#out + 1] = "\\a"
        elseif b == 8 then out[#out + 1] = "\\b"
        elseif b == 12 then out[#out + 1] = "\\f"
        elseif b == 11 then out[#out + 1] = "\\v"
        elseif b >= 32 and b <= 126 then out[#out + 1] = c
        else out[#out + 1] = string.format("\\%03d", b) end
    end
    out[#out + 1] = '"'
    return table.concat(out)
end

local function number_string(n)
    if type(n) ~= "number" then return tostring(n) end
    if n ~= n then return "(0/0)" end
    if n == math.huge then return "(1/0)" end
    if n == -math.huge then return "(-1/0)" end
    if n % 1 == 0 and math.abs(n) < 1e15 then return string.format("%.0f", n) end
    return string.format("%.17g", n)
end

local function expr_precedence(n)
    if n.tag == "binary" then return BIN_PRIORITY[n.operator] or 0 end
    if n.tag == "unary" then return 11 end
    if n.tag == "paren" then return 14 end
    return 13
end

local function needs_parens(child, parent_prec, right_assoc)
    local p = expr_precedence(child)
    if p < parent_prec then return true end
    if p == parent_prec and parent_prec < 13 and not right_assoc then return true end
    return false
end

local print_expr
local print_block
local print_statement

local function indent(level)
    return string.rep("    ", level)
end

local function print_params(func)
    local parts = {}
    for i, p in ipairs(func.params or {}) do
        local annotation = func.param_types and func.param_types[i]
        parts[#parts + 1] = p .. (annotation and (": " .. annotation) or "")
    end
    return table.concat(parts, ", ")
end

local function print_return_type(func)
    return func.return_type and (": " .. func.return_type) or ""
end

print_expr = function(n, parent_prec, right_side)
    parent_prec = parent_prec or 0
    local tag = n.tag
    if tag == "nil" then return "nil" end
    if tag == "literal" then
        if n.value == nil then return "nil" end
        return n.value and "true" or "false"
    elseif tag == "number" then
        return n.raw and type(n.value) == "number" and number_string(n.value) or number_string(n.value)
    elseif tag == "string" then
        return quote_string(n.value or "")
    elseif tag == "name" then
        return n.name
    elseif tag == "vararg" then
        return "..."
    elseif tag == "paren" then
        return "(" .. print_expr(n.expression, 0) .. ")"
    elseif tag == "unary" then
        local operand = print_expr(n.operand, 11)
        if needs_parens(n.operand, 11) then operand = "(" .. operand .. ")" end
        local op = n.operator
        local separator = (op == "not") and " " or ""
        return op .. separator .. operand
    elseif tag == "binary" then
        local p = expr_precedence(n)
        local left = print_expr(n.left, p, false)
        local right = print_expr(n.right, p, true)
        if needs_parens(n.left, p, false) then left = "(" .. left .. ")" end
        if needs_parens(n.right, p, RIGHT_ASSOC[n.operator]) then right = "(" .. right .. ")" end
        local op = n.operator
        local sep = (op == "and" or op == "or" or (op:match("^[%a]") and op ~= "..")) and " " or " "
        return left .. sep .. op .. sep .. right
    elseif tag == "index" then
        local object = print_expr(n.object, 13)
        if n.object.tag ~= "name" and n.object.tag ~= "index" and n.object.tag ~= "call" and n.object.tag ~= "method_call" and n.object.tag ~= "paren" then
            object = "(" .. object .. ")"
        end
        if n.key.tag == "string" and n.key.raw == nil and n.object.tag ~= "paren" then
            -- Dot notation is used only for valid identifiers. The parser marks
            -- dot keys with raw=nil; computed string keys retain their raw value.
            if n.key.value:match("^[%a_][%w_]*$") then return object .. "." .. n.key.value end
        end
        return object .. "[" .. print_expr(n.key, 0) .. "]"
    elseif tag == "call" then
        local func = print_expr(n.func, 13)
        if n.func.tag ~= "name" and n.func.tag ~= "index" and n.func.tag ~= "call" and n.func.tag ~= "method_call" and n.func.tag ~= "paren" then
            func = "(" .. func .. ")"
        end
        local args = {}
        for _, arg in ipairs(n.args or {}) do args[#args + 1] = print_expr(arg, 0) end
        return func .. "(" .. table.concat(args, ", ") .. ")"
    elseif tag == "method_call" then
        local object = print_expr(n.object, 13)
        if n.object.tag ~= "name" and n.object.tag ~= "index" and n.object.tag ~= "call" and n.object.tag ~= "method_call" and n.object.tag ~= "paren" then
            object = "(" .. object .. ")"
        end
        local args = {}
        for _, arg in ipairs(n.args or {}) do args[#args + 1] = print_expr(arg, 0) end
        return object .. ":" .. n.method .. "(" .. table.concat(args, ", ") .. ")"
    elseif tag == "function" then
        return "function(" .. print_params(n) .. ")" .. print_return_type(n) .. "\n" .. print_block(n.body, 1, true) .. "\nend"
    elseif tag == "table" then
        local fields = {}
        for _, field in ipairs(n.fields or {}) do
            if field.kind == "array" then fields[#fields + 1] = print_expr(field.value, 0)
            elseif field.kind == "name" then fields[#fields + 1] = field.key.value .. " = " .. print_expr(field.value, 0)
            else fields[#fields + 1] = "[" .. print_expr(field.key, 0) .. "] = " .. print_expr(field.value, 0) end
        end
        return "{" .. table.concat(fields, ", ") .. "}"
    end
    return "-- unsupported expression: " .. tostring(tag)
end

print_block = function(body, level, inline_function)
    level = level or 0
    local lines = {}
    for _, statement in ipairs(body or {}) do
        local text = print_statement(statement, level)
        if text ~= "" then lines[#lines + 1] = text end
    end
    if inline_function and #lines == 0 then return indent(level) end
    return table.concat(lines, "\n")
end

print_statement = function(n, level)
    level = level or 0
    local pad = indent(level)
    local tag = n.tag
    if tag == "local" then
        local declared = {}
        for i, name in ipairs(n.names or {}) do
            local annotation = n.types and n.types[i]
            declared[#declared + 1] = name .. (annotation and (": " .. annotation) or "")
        end
        local names = table.concat(declared, ", ")
        if #(n.values or {}) > 0 then
            local values = {}
            for _, value in ipairs(n.values) do values[#values + 1] = print_expr(value, 0) end
            return pad .. "local " .. names .. " = " .. table.concat(values, ", ")
        end
        return pad .. "local " .. names
    elseif tag == "local_function" then
        return pad .. "local function " .. n.name .. "(" .. print_params(n.func) .. ")" .. print_return_type(n.func) .. "\n"
            .. print_block(n.func.body, level + 1) .. "\n" .. pad .. "end"
    elseif tag == "function_statement" then
        local target = print_expr(n.target, 13)
        if n.method then target = target .. ":" .. n.method end
        return pad .. "function " .. target .. "(" .. print_params(n.func) .. ")" .. print_return_type(n.func) .. "\n"
            .. print_block(n.func.body, level + 1) .. "\n" .. pad .. "end"
    elseif tag == "if" then
        local lines = {}
        for i, clause in ipairs(n.clauses or {}) do
            local prefix = i == 1 and "if " or "elseif "
            lines[#lines + 1] = pad .. prefix .. print_expr(clause.condition, 0) .. " then"
            local body = print_block(clause.body, level + 1)
            if body ~= "" then lines[#lines + 1] = body end
        end
        if n.otherwise then
            lines[#lines + 1] = pad .. "else"
            local body = print_block(n.otherwise, level + 1)
            if body ~= "" then lines[#lines + 1] = body end
        end
        lines[#lines + 1] = pad .. "end"
        return table.concat(lines, "\n")
    elseif tag == "while" then
        local body = print_block(n.body, level + 1)
        return pad .. "while " .. print_expr(n.condition, 0) .. " do\n" .. (body ~= "" and body .. "\n" or "") .. pad .. "end"
    elseif tag == "repeat" then
        local body = print_block(n.body, level + 1)
        return pad .. "repeat\n" .. (body ~= "" and body .. "\n" or "") .. pad .. "until " .. print_expr(n.condition, 0)
    elseif tag == "numeric_for" then
        local header = pad .. "for " .. n.name .. " = " .. print_expr(n.initial, 0) .. ", " .. print_expr(n.limit, 0)
        if n.step then header = header .. ", " .. print_expr(n.step, 0) end
        local body = print_block(n.body, level + 1)
        return header .. " do\n" .. (body ~= "" and body .. "\n" or "") .. pad .. "end"
    elseif tag == "generic_for" then
        local values = {}
        for _, value in ipairs(n.values or {}) do values[#values + 1] = print_expr(value, 0) end
        local body = print_block(n.body, level + 1)
        return pad .. "for " .. table.concat(n.names or {}, ", ") .. " in " .. table.concat(values, ", ") .. " do\n"
            .. (body ~= "" and body .. "\n" or "") .. pad .. "end"
    elseif tag == "do" then
        local body = print_block(n.body, level + 1)
        return pad .. "do\n" .. (body ~= "" and body .. "\n" or "") .. pad .. "end"
    elseif tag == "return" then
        local values = {}
        for _, value in ipairs(n.values or {}) do values[#values + 1] = print_expr(value, 0) end
        return pad .. "return" .. (#values > 0 and " " .. table.concat(values, ", ") or "")
    elseif tag == "break" then return pad .. "break"
    elseif tag == "continue" then return pad .. "continue"
    elseif tag == "goto" then return pad .. "goto " .. n.name
    elseif tag == "label" then return pad .. "::" .. n.name .. "::"
    elseif tag == "assignment" then
        local targets, values = {}, {}
        for _, target in ipairs(n.targets or {}) do targets[#targets + 1] = print_expr(target, 0) end
        for _, value in ipairs(n.values or {}) do values[#values + 1] = print_expr(value, 0) end
        return pad .. table.concat(targets, ", ") .. " " .. (n.operator or "=") .. " " .. table.concat(values, ", ")
    elseif tag == "expression" then
        return pad .. print_expr(n.expression, 0)
    elseif tag == "type_alias" then
        return pad .. (n.exported and "export " or "") .. "type " .. n.name .. " = " .. (n.raw_type or "")
    end
    return pad .. "-- unsupported statement: " .. tostring(tag)
end

function Ast.print(source_ast)
    return print_block(source_ast.body or source_ast, 0) .. "\n"
end

function Ast.quote_string(value)
    return quote_string(value)
end

function Ast.number_string(value)
    return number_string(value)
end

function Ast.expr_precedence(value)
    return expr_precedence(value)
end

function Ast.walk(node, callback)
    if type(node) ~= "table" or not node.tag then return end
    callback(node)
    for key, value in pairs(node) do
        if key ~= "tag" then
            if type(value) == "table" then
                if value.tag then Ast.walk(value, callback)
                else
                    for _, child in ipairs(value) do
                        if type(child) == "table" then
                            if child.tag then Ast.walk(child, callback)
                            elseif key == "body" or key == "otherwise" then Ast.walk(child, callback) end
                        end
                    end
                end
            end
        end
    end
end

function Ast.is_name(n, name)
    return type(n) == "table" and n.tag == "name" and (name == nil or n.name == name)
end

function Ast.name_path(n)
    if not n then return nil end
    if n.tag == "name" then return n.name end
    if n.tag == "index" and n.key.tag == "string" then
        local base = Ast.name_path(n.object)
        if base then return base .. "." .. n.key.value end
    end
    return nil
end

function Ast.clone(value, seen)
    if type(value) ~= "table" then return value end
    seen = seen or {}
    if seen[value] then return seen[value] end
    local result = {}
    seen[value] = result
    for k, v in pairs(value) do result[Ast.clone(k, seen)] = Ast.clone(v, seen) end
    return setmetatable(result, getmetatable(value))
end

return Ast

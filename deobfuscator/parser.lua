-- Recursive-descent parser for the Lua subset emitted by Hercules.
-- The AST is deliberately plain tables so passes can be written without a
-- third-party parser or a runtime-specific abstract syntax tree.

local Lexer = require("deobfuscator/lexer")

local Parser = {}
Parser.__index = Parser

local BLOCK_FOLLOW = {
    ["end"] = true, ["else"] = true, ["elseif"] = true,
    ["until"] = true, ["<eof>"] = true,
}

local BIN_PRIORITY = {
    ["or"] = 1,
    ["and"] = 2,
    ["=="] = 3, ["~="] = 3, ["<"] = 3, [">"] = 3, ["<="] = 3, [">="] = 3,
    ["|"] = 4,
    ["~"] = 5,
    ["&"] = 6,
    ["<<"] = 7, [">>"] = 7,
    [".."] = 8,
    ["+"] = 9, ["-"] = 9,
    ["*"] = 10, ["/"] = 10, ["//"] = 10, ["%"] = 10,
    ["^"] = 12,
}

local RIGHT_ASSOC = { [".."] = true, ["^"] = true }

local function is_syntax_token(token)
    return token and (token.type == "keyword" or token.type == "symbol")
end

local function node(tag, fields)
    local n = { tag = tag }
    for k, v in pairs(fields or {}) do n[k] = v end
    return n
end

function Parser.new(source)
    local lexer = Lexer.new(source)
    local tokens = lexer:all()
    return setmetatable({ tokens = tokens, index = 1, source = source }, Parser)
end

function Parser:peek(offset)
    return self.tokens[self.index + (offset or 0)] or self.tokens[#self.tokens]
end

function Parser:take()
    local token = self:peek()
    if token.type ~= "eof" then self.index = self.index + 1 end
    return token
end

function Parser:is(value)
    local token = self:peek()
    return is_syntax_token(token) and token.value == value
end

function Parser:is_block_follow(offset)
    local token = self:peek(offset)
    return is_syntax_token(token) and BLOCK_FOLLOW[token.value] == true
end

function Parser:match(value)
    if self:is(value) then return self:take() end
    return nil
end

function Parser:expect(value)
    local token = self:peek()
    if not is_syntax_token(token) or token.value ~= value then
        error(string.format("%d: expected '%s', got '%s' (%s)", token.line, value, token.value, token.type), 0)
    end
    return self:take()
end

function Parser:expect_name()
    local token = self:peek()
    if token.type ~= "name" then
        error(string.format("%d: expected name, got '%s'", token.line, token.value), 0)
    end
    return self:take().value
end

function Parser:parse_name_list(stops)
    local names, types = {}, {}
    while true do
        names[#names + 1] = self:expect_name()
        local annotation
        if self:is(":") then
            self:take()
            annotation = self:skip_type({
                [","] = true, ["="] = true, [")"] = true, ["do"] = true, ["then"] = true,
            })
        end
        types[#names] = annotation
        if not self:match(",") then break end
    end
    return names, types
end

function Parser:skip_type(stops)
    local depth = 0
    local raw = {}
    while self:peek().type ~= "eof" do
        local value = self:peek().value
        if depth == 0 and (stops[value] or BLOCK_FOLLOW[value]) then break end
        if value == "(" or value == "{" or value == "[" then depth = depth + 1
        elseif value == ")" or value == "}" or value == "]" then
            if depth == 0 then break end
            depth = depth - 1
        end
        raw[#raw + 1] = self:take().raw
    end
    return table.concat(raw, " ")
end

function Parser:parse_block(stops)
    stops = stops or {}
    local statements = {}
    while self:peek().type ~= "eof" and not (is_syntax_token(self:peek()) and stops[self:peek().value]) do
        if self:match(";") then
            -- Empty statement.
        else
            statements[#statements + 1] = self:parse_statement()
            self:match(";")
        end
    end
    return statements
end

function Parser:parse_statement()
    local token = self:peek()
    local value = is_syntax_token(token) and token.value or ""
    -- Luau's type/export/continue words are contextual names in the lexer.
    -- Recognize them only in statement position; ordinary calls such as
    -- type(...) must continue through the normal expression parser.
    if token.type == "name" and (token.value == "type" or token.value == "export" or token.value == "continue") then
        value = token.value
    end

    if value == "local" then
        self:take()
        if self:match("function") then
            local name = self:expect_name()
            local func = self:parse_funcbody()
            return node("local_function", { name = name, func = func })
        end
        local names, types = self:parse_name_list()
        local values = {}
        if self:match("=") then values = self:parse_expr_list() end
        return node("local", { names = names, values = values, types = types })
    elseif value == "function" then
        self:take()
        local target = node("name", { name = self:expect_name() })
        while self:match(".") do
            target = node("index", { object = target, key = node("string", { value = self:expect_name() }) })
        end
        local method
        if self:match(":") then
            method = self:expect_name()
        end
        local func = self:parse_funcbody(method)
        return node("function_statement", { target = target, func = func, method = method })
    elseif value == "if" then
        self:take()
        local clauses = {}
        local condition = self:parse_expr()
        self:expect("then")
        clauses[#clauses + 1] = { condition = condition, body = self:parse_block({ ["elseif"] = true, ["else"] = true, ["end"] = true }) }
        while self:match("elseif") do
            local cond = self:parse_expr()
            self:expect("then")
            clauses[#clauses + 1] = { condition = cond, body = self:parse_block({ ["elseif"] = true, ["else"] = true, ["end"] = true }) }
        end
        local otherwise
        if self:match("else") then otherwise = self:parse_block({ ["end"] = true }) end
        self:expect("end")
        return node("if", { clauses = clauses, otherwise = otherwise })
    elseif value == "while" then
        self:take()
        local condition = self:parse_expr()
        self:expect("do")
        local body = self:parse_block({ ["end"] = true })
        self:expect("end")
        return node("while", { condition = condition, body = body })
    elseif value == "repeat" then
        self:take()
        local body = self:parse_block({ ["until"] = true })
        self:expect("until")
        return node("repeat", { body = body, condition = self:parse_expr() })
    elseif value == "for" then
        self:take()
        local first = self:expect_name()
        if self:match("=") then
            local initial = self:parse_expr()
            self:expect(",")
            local limit = self:parse_expr()
            local step
            if self:match(",") then step = self:parse_expr() end
            self:expect("do")
            local body = self:parse_block({ ["end"] = true })
            self:expect("end")
            return node("numeric_for", { name = first, initial = initial, limit = limit, step = step, body = body })
        end
        local names = { first }
        while self:match(",") do names[#names + 1] = self:expect_name() end
        self:expect("in")
        local values = self:parse_expr_list()
        self:expect("do")
        local body = self:parse_block({ ["end"] = true })
        self:expect("end")
        return node("generic_for", { names = names, values = values, body = body })
    elseif value == "do" then
        self:take()
        local body = self:parse_block({ ["end"] = true })
        self:expect("end")
        return node("do", { body = body })
    elseif value == "return" then
        self:take()
        local values = {}
        if not self:is_block_follow() and not self:is(";") then values = self:parse_expr_list() end
        return node("return", { values = values })
    elseif value == "break" then
        self:take()
        return node("break", {})
    elseif value == "continue" and (self:is_block_follow(1) or (is_syntax_token(self:peek(1)) and self:peek(1).value == ";")) then
        self:take()
        return node("continue", {})
    elseif value == "goto" then
        self:take()
        return node("goto", { name = self:expect_name() })
    elseif value == "::" then
        self:take()
        local name = self:expect_name()
        self:expect("::")
        return node("label", { name = name })
    elseif (value == "type" and self:peek(1).type == "name")
        or (value == "export" and self:peek(1).value == "type") then
        -- Keep Luau type aliases as opaque statements. They are not transformed
        -- by any Hercules module and are emitted again by the serializer.
        local exported = false
        if value == "export" then self:take(); exported = true end
        self:take() -- contextual `type` name token
        local name = self:expect_name()
        self:expect("=")
        local raw = {}
        local depth = 0
        local alias_line = token.line
        while self:peek().type ~= "eof" do
            local current = self:peek()
            local v = current.value
            local previous = raw[#raw]
            local continues_type = previous == "|" or previous == "&" or previous == "=" or previous == "->"
                or v == "|" or v == "&"
            if depth == 0 and (#raw > 0 and current.line > alias_line and not continues_type) then break end
            if depth == 0 and (v == ";" or BLOCK_FOLLOW[v] or v == "local" or v == "function" or v == "if" or v == "for" or v == "while" or v == "return") then break end
            if v == "{" or v == "(" or v == "[" then depth = depth + 1
            elseif v == "}" or v == ")" or v == "]" then depth = math.max(0, depth - 1) end
            raw[#raw + 1] = self:take().raw
        end
        return node("type_alias", { name = name, exported = exported, raw_type = table.concat(raw, " ") })
    end

    local first = self:parse_prefix()
    if self:is("=") or self:is(",") or self:is("+=") or self:is("-=") or self:is("*=") or self:is("/=") or self:is("%=") or self:is("^=") or self:is("//=") then
        local targets = { first }
        local operator = "="
        if self:peek().value:match("=$") and self:peek().value ~= "==" and self:peek().value ~= "~=" and self:peek().value ~= "<=" and self:peek().value ~= ">=" then
            operator = self:take().value
            if operator == "=" then
                while self:match(",") do targets[#targets + 1] = self:parse_prefix() end
            end
        else
            self:expect(",")
            while true do
                targets[#targets + 1] = self:parse_prefix()
                if not self:match(",") then break end
            end
            self:expect("=")
        end
        local values = self:parse_expr_list()
        return node("assignment", { targets = targets, values = values, operator = operator })
    end
    if first.tag ~= "call" and first.tag ~= "method_call" then
        error(string.format("%d: expected assignment or function call", token.line), 0)
    end
    return node("expression", { expression = first })
end

function Parser:parse_expr_list()
    local values = { self:parse_expr() }
    while self:match(",") do values[#values + 1] = self:parse_expr() end
    return values
end

function Parser:parse_expr(min_priority)
    min_priority = min_priority or 0
    local left
    local token = self:peek()
    if (token.type == "keyword" and token.value == "not")
        or (token.type == "symbol" and (token.value == "-" or token.value == "#" or token.value == "~")) then
        self:take()
        left = node("unary", { operator = token.value, operand = self:parse_expr(11) })
    else
        left = self:parse_simple()
    end

    while true do
        local op_token = self:peek()
        local op = op_token.value
        local priority = is_syntax_token(op_token) and BIN_PRIORITY[op] or nil
        if not priority or priority < min_priority then break end
        self:take()
        local next_min = RIGHT_ASSOC[op] and priority or priority + 1
        local right = self:parse_expr(next_min)
        left = node("binary", { operator = op, left = left, right = right })
    end
    return left
end

function Parser:parse_simple()
    local token = self:peek()
    local value = token.value
    if token.type == "number" then
        self:take()
        return node("number", { value = token.value, raw = token.raw })
    elseif token.type == "string" then
        self:take()
        return node("string", { value = token.value, raw = token.raw })
    elseif token.type == "keyword" and (value == "nil" or value == "true" or value == "false") then
        self:take()
        if value == "nil" then return node("literal", { value = nil }) end
        return node("literal", { value = value == "true" })
    elseif is_syntax_token(token) and value == "..." then
        self:take()
        return node("vararg", {})
    elseif is_syntax_token(token) and value == "function" then
        self:take()
        return self:parse_funcbody()
    elseif is_syntax_token(token) and value == "{" then
        return self:parse_table()
    elseif (is_syntax_token(token) and value == "(") or token.type == "name" then
        return self:parse_prefix()
    end
    error(string.format("%d: unexpected token '%s' in expression", token.line, value), 0)
end

function Parser:parse_prefix()
    local token = self:peek()
    local expression
    if token.type == "name" then
        self:take()
        expression = node("name", { name = token.value })
    elseif self:match("(") then
        expression = node("paren", { expression = self:parse_expr() })
        self:expect(")")
    else
        error(string.format("%d: expected prefix expression, got '%s'", token.line, token.value), 0)
    end

    while true do
        if self:match(".") then
            expression = node("index", { object = expression, key = node("string", { value = self:expect_name() }) })
        elseif self:match("[") then
            local key = self:parse_expr()
            self:expect("]")
            expression = node("index", { object = expression, key = key })
        elseif self:match(":") then
            local method = self:expect_name()
            local args = self:parse_call_args()
            expression = node("method_call", { object = expression, method = method, args = args })
        elseif self:is("(") or self:is("{") or self:peek().type == "string" then
            expression = node("call", { func = expression, args = self:parse_call_args() })
        else
            break
        end
    end
    return expression
end

function Parser:parse_call_args()
    if self:match("(") then
        local args = {}
        if not self:is(")") then args = self:parse_expr_list() end
        self:expect(")")
        return args
    elseif self:is("{") then
        return { self:parse_table() }
    elseif self:peek().type == "string" then
        return { self:parse_simple() }
    end
    error(string.format("%d: expected function arguments", self:peek().line), 0)
end

function Parser:parse_table()
    self:expect("{")
    local fields = {}
    while not self:is("}") do
        local field
        if self:match("[") then
            local key = self:parse_expr()
            self:expect("]")
            self:expect("=")
            field = node("table_field", { key = key, value = self:parse_expr(), kind = "computed" })
        elseif self:peek().type == "name" and is_syntax_token(self:peek(1)) and self:peek(1).value == "=" then
            local key = self:take().value
            self:take()
            field = node("table_field", { key = node("string", { value = key }), value = self:parse_expr(), kind = "name" })
        else
            field = node("table_field", { value = self:parse_expr(), kind = "array" })
        end
        fields[#fields + 1] = field
        if not self:match(",") and not self:match(";") then break end
    end
    self:expect("}")
    return node("table", { fields = fields })
end

function Parser:parse_funcbody(method)
    self:expect("(")
    local params, param_types = {}, {}
    local vararg = false
    if not self:is(")") then
        while true do
            if self:match("...") then
                vararg = true
                params[#params + 1] = "..."
                param_types[#params] = nil
                break
            end
            params[#params + 1] = self:expect_name()
            local annotation
            if self:is(":") then
                self:take()
                annotation = self:skip_type({ [","] = true, [")"] = true })
            end
            param_types[#params] = annotation
            if not self:match(",") then break end
        end
    end
    self:expect(")")
    local return_type
    if self:is(":") then
        self:take()
        return_type = self:skip_type({
            ["local"] = true, ["function"] = true, ["if"] = true, ["for"] = true,
            ["while"] = true, ["return"] = true, ["do"] = true, ["type"] = true,
            ["export"] = true,
        })
    end
    local body = self:parse_block({ ["end"] = true })
    self:expect("end")
    return node("function", {
        params = params, param_types = param_types, vararg = vararg,
        return_type = return_type, body = body, method = method,
    })
end

function Parser:parse()
    local body = self:parse_block()
    if self:peek().type ~= "eof" then
        error(string.format("%d: unexpected token '%s'", self:peek().line, self:peek().value), 0)
    end
    return node("block", { body = body })
end

return Parser

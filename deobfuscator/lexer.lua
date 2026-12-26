-- A small, dependency-free Lua lexer used by the Hercules deobfuscator.
-- It accepts Lua 5.1/5.2/5.3/5.4 and the common Luau lexical extensions.

local Lexer = {}
Lexer.__index = Lexer

local KEYWORDS = {}
for word in ("and break do else elseif end false for function goto if in local nil not or repeat return then true until while"):gmatch("%S+") do
    KEYWORDS[word] = true
end

local function is_name_start(c)
    return c and (c:match("[%a_]") ~= nil)
end

local function is_name_char(c)
    return c and (c:match("[%w_]") ~= nil)
end

local function is_digit(c)
    return c and (c:match("%d") ~= nil)
end

local function long_bracket(source, pos)
    local equals = source:match("^%[(=*)%[", pos)
    if not equals then return nil end
    local close = "]" .. equals .. "]"
    local first, last = source:find(close, pos + #equals + 2, true)
    if not first then return nil, close end
    return {
        value = source:sub(pos + #equals + 2, first - 1):gsub("^\r?\n", ""),
        raw = source:sub(pos, last),
        first = first,
        last = last,
        close = close,
    }, close
end

local function decode_short_string(source, pos, quote)
    local out = {}
    local i = pos + 1
    while i <= #source do
        local c = source:sub(i, i)
        if c == quote then
            return {
                value = table.concat(out),
                raw = source:sub(pos, i),
                last = i,
            }
        elseif c == "\\" then
            local n = source:sub(i + 1, i + 1)
            if n == "" then
                return nil, "unterminated string escape"
            elseif n == "\n" or n == "\r" then
                out[#out + 1] = "\n"
                i = i + 2
                if n == "\r" and source:sub(i, i) == "\n" then i = i + 1 end
            elseif n == "z" then
                i = i + 2
                while i <= #source and source:sub(i, i):match("%s") do i = i + 1 end
            elseif n == "x" then
                local hex = source:sub(i + 2, i + 3)
                if not hex:match("^%x%x$") then return nil, "invalid \\x escape" end
                out[#out + 1] = string.char(tonumber(hex, 16))
                i = i + 4
            elseif n == "u" and source:sub(i + 2, i + 2) == "{" then
                local close = source:find("}", i + 3, true)
                local hex = close and source:sub(i + 3, close - 1) or ""
                if not close or not hex:match("^%x+$") then return nil, "invalid \\u escape" end
                local cp = tonumber(hex, 16)
                -- Encode a Unicode code point as UTF-8 without requiring lua-utf8.
                local function utf8(cp)
                    if cp <= 0x7F then return string.char(cp) end
                    if cp <= 0x7FF then
                        return string.char(0xC0 + math.floor(cp / 0x40), 0x80 + cp % 0x40)
                    end
                    if cp <= 0xFFFF then
                        return string.char(
                            0xE0 + math.floor(cp / 0x1000),
                            0x80 + math.floor(cp / 0x40) % 0x40,
                            0x80 + cp % 0x40
                        )
                    end
                    return string.char(
                        0xF0 + math.floor(cp / 0x40000),
                        0x80 + math.floor(cp / 0x1000) % 0x40,
                        0x80 + math.floor(cp / 0x40) % 0x40,
                        0x80 + cp % 0x40
                    )
                end
                out[#out + 1] = utf8(cp)
                i = close + 1
            elseif is_digit(n) then
                local digits = n
                local j = i + 2
                while j <= i + 3 and is_digit(source:sub(j, j)) and #digits < 3 do
                    digits = digits .. source:sub(j, j)
                    j = j + 1
                end
                local byte = tonumber(digits)
                if byte > 255 then return nil, "decimal escape too large" end
                out[#out + 1] = string.char(byte)
                i = j
            else
                local escapes = {
                    a = "\a", b = "\b", f = "\f", n = "\n", r = "\r",
                    t = "\t", v = "\v", ["\\"] = "\\", ["\""] = "\"", ["'"] = "'",
                }
                out[#out + 1] = escapes[n] or n
                i = i + 2
            end
        else
            out[#out + 1] = c
            i = i + 1
        end
    end
    return nil, "unterminated string"
end

function Lexer.new(source)
    return setmetatable({ source = source, pos = 1, line = 1 }, Lexer)
end

function Lexer:error(message)
    error(string.format("%d:%d: %s", self.line, self.pos, message), 0)
end

function Lexer:peek(offset)
    return self.source:sub(self.pos + (offset or 0), self.pos + (offset or 0))
end

function Lexer:advance(count)
    count = count or 1
    local text = self.source:sub(self.pos, self.pos + count - 1)
    local newlines = text:gsub("[^\n]", "")
    self.line = self.line + #newlines
    self.pos = self.pos + count
    return text
end

function Lexer:skip_trivia()
    local source = self.source
    if self.pos == 1 and source:sub(1, 2) == "#" then
        local nl = source:find("\n", 1, true)
        self.pos = nl and nl + 1 or #source + 1
        self.line = 2
    end
    while self.pos <= #source do
        local c = self:peek()
        if c:match("%s") then
            self:advance()
        elseif c == "-" and self:peek(1) == "-" then
            local bracket, close = long_bracket(source, self.pos + 2)
            if bracket then
                local old_pos = self.pos
                self.pos = bracket.last + 1
                local comment = source:sub(old_pos, self.pos - 1)
                self.line = self.line + select(2, comment:gsub("\n", ""))
            else
                local nl = source:find("\n", self.pos, true)
                self.pos = nl and nl + 1 or #source + 1
                if nl then self.line = self.line + 1 end
            end
        else
            break
        end
    end
end

local MULTI_SYMBOLS = {
    "...", "//=", "<<=", ">>=", "==", "~=", "<=", ">=", "::", "->",
    "+=", "-=", "*=", "/=", "%=", "^=", "..", "//", "<<", ">>", "&~",
}

function Lexer:next()
    self:skip_trivia()
    local source = self.source
    local pos = self.pos
    if pos > #source then
        return { type = "eof", value = "<eof>", raw = "", line = self.line, start = pos, finish = pos }
    end

    local start_line = self.line
    local c = self:peek()
    local token = { line = start_line, start = pos }

    if c == '"' or c == "'" then
        local decoded, err = decode_short_string(source, pos, c)
        if not decoded then self:error(err) end
        token.type, token.value, token.raw = "string", decoded.value, decoded.raw
        self.pos = decoded.last + 1
    elseif c == "[" then
        local bracket = long_bracket(source, pos)
        if bracket then
            token.type, token.value, token.raw = "string", bracket.value, bracket.raw
            self.pos = bracket.last + 1
        else
            token.type, token.value, token.raw = "symbol", "[", "["
            self:advance()
        end
    elseif is_name_start(c) then
        local i = pos + 1
        while i <= #source and is_name_char(source:sub(i, i)) do i = i + 1 end
        local word = source:sub(pos, i - 1)
        token.type = KEYWORDS[word] and "keyword" or "name"
        token.value, token.raw = word, word
        self.pos = i
    elseif is_digit(c) or (c == "." and is_digit(self:peek(1))) then
        local i = pos
        local lower = source:sub(pos, pos + 1):lower()
        if lower == "0x" then
            i = pos + 2
            while i <= #source and source:sub(i, i):match("[%x_]") do i = i + 1 end
            if source:sub(i, i) == "." and source:sub(i + 1, i + 1) ~= "." then
                i = i + 1
                while i <= #source and source:sub(i, i):match("[%x_]") do i = i + 1 end
            end
            if source:sub(i, i):lower() == "p" then
                i = i + 1
                if source:sub(i, i):match("[+%-]") then i = i + 1 end
                while i <= #source and is_digit(source:sub(i, i)) do i = i + 1 end
            end
        elseif lower == "0b" then
            i = pos + 2
            while i <= #source and source:sub(i, i):match("[01_]") do i = i + 1 end
        else
            while i <= #source and source:sub(i, i):match("[%d_]") do i = i + 1 end
            if source:sub(i, i) == "." and source:sub(i + 1, i + 1) ~= "." then
                i = i + 1
                while i <= #source and source:sub(i, i):match("[%d_]") do i = i + 1 end
            end
            if source:sub(i, i):lower() == "e" then
                i = i + 1
                if source:sub(i, i):match("[+%-]") then i = i + 1 end
                while i <= #source and source:sub(i, i):match("[%d_]") do i = i + 1 end
            end
        end
        token.raw = source:sub(pos, i - 1)
        local clean = token.raw:gsub("_", "")
        local value
        if clean:lower():match("^0b") then
            value = tonumber(clean:sub(3), 2)
        else
            value = tonumber(clean)
        end
        token.type, token.value = "number", value or token.raw
        self.pos = i
    else
        local symbol
        for _, candidate in ipairs(MULTI_SYMBOLS) do
            if source:sub(pos, pos + #candidate - 1) == candidate then
                symbol = candidate
                break
            end
        end
        symbol = symbol or c
        token.type, token.value, token.raw = "symbol", symbol, symbol
        self:advance(#symbol)
    end

    token.finish = self.pos - 1
    return token
end

function Lexer:all()
    local tokens = {}
    while true do
        local token = self:next()
        tokens[#tokens + 1] = token
        if token.type == "eof" then return tokens end
    end
end

return Lexer

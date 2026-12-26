-- Lua chunk readers and Hercules VM payload decoder.
-- No input bytecode is executed: all parsing is bounded and side-effect free.

local Lexer = require("deobfuscator/lexer")

local Bytecode = {}

local OPCODES_51 = {}
local names51 = [[MOVE LOADK LOADBOOL LOADNIL GETUPVAL GETGLOBAL GETTABLE SETGLOBAL SETUPVAL SETTABLE
NEWTABLE SELF ADD SUB MUL DIV MOD POW UNM NOT LEN CONCAT JMP EQ LT LE TEST TESTSET CALL TAILCALL
RETURN FORLOOP FORPREP TFORLOOP SETLIST CLOSE CLOSURE VARARG]]
local index = 0
for name in names51:gmatch("%S+") do OPCODES_51[index] = name; index = index + 1 end

local OPCODES_54 = {}
local names54 = [[MOVE LOADI LOADF LOADK LOADKX LOADFALSE LFALSESKIP LOADTRUE LOADNIL GETUPVAL SETUPVAL
GETTABUP GETTABLE GETI GETFIELD SETTABUP SETTABLE SETI SETFIELD NEWTABLE SELF ADDI ADDK SUBK MULK MODK POWK
DIVK IDIVK BANDK BORK BXORK SHRI SHLI ADD SUB MUL MOD POW DIV IDIV BAND BOR BXOR SHL SHR MMBIN MMBINI MMBINK
UNM BNOT NOT LEN CONCAT CLOSE TBC JMP EQ LT LE EQK EQI LTI LEI GTI GEI TEST TESTSET CALL TAILCALL RETURN
RETURN0 RETURN1 FORLOOP FORPREP TFORPREP TFORCALL TFORLOOP SETLIST CLOSURE VARARG VARARGPREP EXTRAARG]]
index = 0
for name in names54:gmatch("%S+") do OPCODES_54[index] = name; index = index + 1 end

local Reader = {}
Reader.__index = Reader

function Reader.new(data)
    return setmetatable({ data = data, pos = 1 }, Reader)
end

function Reader:remaining()
    return #self.data - self.pos + 1
end

function Reader:bytes(count)
    if count < 0 or self.pos + count - 1 > #self.data then error("truncated Lua bytecode", 0) end
    local result = self.data:sub(self.pos, self.pos + count - 1)
    self.pos = self.pos + count
    return result
end

function Reader:byte()
    if self.pos > #self.data then error("truncated Lua bytecode", 0) end
    local value = self.data:byte(self.pos)
    self.pos = self.pos + 1
    return value
end

function Reader:uint(size)
    local value, multiplier = 0, 1
    for _ = 0, size - 1 do
        value = value + self:byte() * multiplier
        multiplier = multiplier * 256
    end
    return value
end

function Reader:int(size)
    local value = self:uint(size)
    local sign_bit = 1
    local modulus = 1
    for _ = 1, size - 1 do sign_bit = sign_bit * 256 end
    sign_bit = sign_bit * 128
    for _ = 1, size do modulus = modulus * 256 end
    if size > 0 and value >= sign_bit then value = value - modulus end
    return value
end

function Reader:double()
    -- Lua's supported dumps are little-endian IEEE-754. Convert through the
    -- host's string.pack when available, with a portable fallback for 5.1.
    if string.pack then
        local bytes = self:bytes(8)
        return string.unpack("<d", bytes)
    end
    error("64-bit floating point bytecode requires Lua 5.3+", 0)
end

function Reader:dump_size()
    local value = 0
    while true do
        local byte = self:byte()
        value = value * 128 + (byte % 128)
        if byte >= 128 then return value end
        if value > 0x7FFFFFFFFFFFFFFF then error("oversized Lua bytecode integer", 0) end
    end
end

function Reader:string()
    local size = self:dump_size()
    if size == 0 then return nil end
    if size < 1 then error("invalid Lua string length", 0) end
    return self:bytes(size - 1)
end

function Reader:fixed_string(size_size)
    local size = self:uint(size_size)
    if size == 0 then return nil end
    return self:bytes(size - 1)
end

local function decode_instruction_51(raw)
    local op = raw % 64
    local a = math.floor(raw / 64) % 256
    local c = math.floor(raw / 16384) % 512
    local b = math.floor(raw / 8388608) % 512
    local bx = math.floor(raw / 16384) % 262144
    return {
        op = op, name = OPCODES_51[op] or ("OP_" .. tostring(op)),
        A = a, B = b, C = c, Bx = bx, sBx = bx - 131071, raw = raw,
    }
end

local function decode_instruction_54(raw)
    local op = raw % 128
    local a = math.floor(raw / 128) % 256
    local k = math.floor(raw / 32768) % 2
    local b = math.floor(raw / 65536) % 256
    local c = math.floor(raw / 16777216) % 256
    local bx = math.floor(raw / 32768) % 131072
    local ax = math.floor(raw / 128) % 33554432
    return {
        op = op, name = OPCODES_54[op] or ("OP_" .. tostring(op)),
        A = a, B = b, C = c, k = k, Bx = bx, sBx = bx - 65535,
        Ax = ax, sJ = ax - 16777215, raw = raw,
    }
end

local function read_function_51(reader, parent_source, sizes)
    local source = reader:fixed_string(sizes.size_t) or parent_source
    local line_defined = reader:int(sizes.int)
    local last_line_defined = reader:int(sizes.int)
    local proto = {
        version = 51, source = source, line_defined = line_defined,
        last_line_defined = last_line_defined, nups = reader:byte(),
        numparams = reader:byte(), is_vararg = reader:byte(), maxstack = reader:byte(),
        code = {}, constants = {}, protos = {}, locvars = {}, upvalue_names = {},
    }
    local code_count = reader:int(sizes.int)
    for i = 1, code_count do
        local raw = reader:uint(sizes.instruction)
        proto.code[i] = decode_instruction_51(raw)
    end
    local constant_count = reader:int(sizes.int)
    for i = 1, constant_count do
        local tag = reader:byte()
        if tag == 0 then proto.constants[i] = nil
        elseif tag == 1 then proto.constants[i] = reader:byte() ~= 0
        elseif tag == 3 then
            if sizes.number == 8 then proto.constants[i] = reader:double()
            else error("unsupported Lua 5.1 float size", 0) end
        elseif tag == 4 then proto.constants[i] = reader:fixed_string(sizes.size_t)
        else error("unknown Lua 5.1 constant tag " .. tostring(tag), 0) end
    end
    local proto_count = reader:int(sizes.int)
    for i = 1, proto_count do proto.protos[i] = read_function_51(reader, source, sizes) end
    local line_count = reader:int(sizes.int)
    proto.lineinfo = {}
    for i = 1, line_count do proto.lineinfo[i] = reader:int(sizes.int) end
    local local_count = reader:int(sizes.int)
    for i = 1, local_count do
        proto.locvars[i] = {
            name = reader:fixed_string(sizes.size_t),
            startpc = reader:int(sizes.int), endpc = reader:int(sizes.int),
        }
    end
    local upvalue_count = reader:int(sizes.int)
    for i = 1, upvalue_count do proto.upvalue_names[i] = reader:fixed_string(sizes.size_t) end
    return proto
end

local function read_function_54(reader, parent_source, sizes)
    local source = reader:string() or parent_source
    local proto = {
        version = 54, source = source,
        line_defined = reader:dump_size(), last_line_defined = reader:dump_size(),
        numparams = reader:byte(), is_vararg = reader:byte(), maxstack = reader:byte(),
        code = {}, constants = {}, protos = {}, locvars = {}, upvalue_names = {}, upvalues = {},
    }
    local code_count = reader:dump_size()
    for i = 1, code_count do
        local raw = reader:uint(sizes.instruction)
        proto.code[i] = decode_instruction_54(raw)
    end
    local constant_count = reader:dump_size()
    for i = 1, constant_count do
        local tag = reader:byte()
        if tag == 0 or tag == 1 or tag == 17 then
            proto.constants[i] = tag == 17 and true or (tag == 1 and false or nil)
        elseif tag == 3 then proto.constants[i] = reader:int(sizes.integer)
        elseif tag == 19 then proto.constants[i] = reader:double()
        elseif tag == 4 or tag == 20 then proto.constants[i] = reader:string()
        else error("unknown Lua 5.4 constant tag " .. tostring(tag), 0) end
    end
    local upvalue_count = reader:dump_size()
    for i = 1, upvalue_count do
        proto.upvalues[i] = { instack = reader:byte(), index = reader:byte(), kind = reader:byte() }
    end
    local proto_count = reader:dump_size()
    for i = 1, proto_count do proto.protos[i] = read_function_54(reader, source, sizes) end
    local line_count = reader:dump_size()
    proto.lineinfo = {}
    for i = 1, line_count do proto.lineinfo[i] = reader:byte(); if proto.lineinfo[i] >= 128 then proto.lineinfo[i] = proto.lineinfo[i] - 256 end end
    local absolute_count = reader:dump_size()
    proto.abslineinfo = {}
    for i = 1, absolute_count do
        proto.abslineinfo[i] = { pc = reader:dump_size(), line = reader:dump_size() }
    end
    local local_count = reader:dump_size()
    for i = 1, local_count do
        proto.locvars[i] = {
            name = reader:string(), startpc = reader:dump_size(), endpc = reader:dump_size(),
        }
    end
    local upvalue_name_count = reader:dump_size()
    for i = 1, upvalue_name_count do proto.upvalue_names[i] = reader:string() end
    return proto
end

function Bytecode.parse(data)
    if type(data) ~= "string" or #data < 12 then error("not a Lua bytecode chunk", 0) end
    if data:sub(1, 4) ~= "\27Lua" then error("not a Lua bytecode chunk", 0) end
    local version = data:byte(5)
    local reader = Reader.new(data)
    reader:bytes(4)
    local actual_version = reader:byte()
    reader:byte() -- format
    if actual_version == 84 then
        reader:bytes(6) -- LUAC_DATA
        local sizes = {
            instruction = reader:byte(), integer = reader:byte(), number = reader:byte(),
        }
        reader:bytes(sizes.integer) -- LUAC_INT
        reader:bytes(sizes.number)  -- LUAC_NUM
        reader:byte()               -- main function upvalue count
        return read_function_54(reader, nil, sizes)
    elseif actual_version == 81 then
        local endian = reader:byte()
        local sizes = {
            int = reader:byte(), size_t = reader:byte(), instruction = reader:byte(), number = reader:byte(),
        }
        reader:byte() -- integral flag
        if endian == 0 then error("big-endian Lua 5.1 chunks are not supported", 0) end
        return read_function_51(reader, nil, sizes)
    end
    error("unsupported Lua bytecode version " .. tostring(actual_version), 0)
end

-- Hercules' custom VM serializer (Serializer.lua), without a Lua chunk header.
local function custom_reader(data)
    return setmetatable({ data = data, pos = 1 }, Reader)
end

local function custom_uint(reader, count)
    return reader:uint(count)
end

local function read_custom_function(reader)
    local proto = {
        version = 51, custom = true, source = nil,
        nups = reader:byte(), numparams = reader:byte(), maxstack = reader:byte(),
        is_vararg = 1, line_defined = 0, last_line_defined = 0,
        code = {}, constants = {}, protos = {}, locvars = {}, upvalue_names = {},
    }
    local code_count = custom_uint(reader, 4)
    for i = 1, code_count do
        local data = custom_uint(reader, 4)
        local enum = reader:byte()
        local kind = reader:byte()
        local a = custom_uint(reader, 2)
        local mode_b, mode_c = reader:byte(), reader:byte()
        local inst = {
            op = enum, name = OPCODES_51[enum] or ("OP_" .. tostring(enum)),
            A = a, raw = data, m = data, custom_type = kind, mode_b = mode_b, mode_c = mode_c,
        }
        if kind == 1 then
            inst.B = custom_uint(reader, 2); inst.C = custom_uint(reader, 2)
            inst.s = mode_b == 1 and inst.B > 255 or false
            inst.a = mode_c == 1 and inst.C > 255 or false
        elseif kind == 2 then
            inst.Bx = custom_uint(reader, 4)
            inst.g = mode_b == 1
            inst.F = inst.Bx
        elseif kind == 3 then inst.sBx = custom_uint(reader, 4) - 131071
        else error("unknown Hercules VM instruction type", 0) end
        proto.code[i] = inst
    end
    local constant_count = custom_uint(reader, 4)
    for i = 1, constant_count do
        local tag = reader:byte()
        if tag == 1 then proto.constants[i] = reader:byte() ~= 0
        elseif tag == 3 then proto.constants[i] = reader:double()
        elseif tag == 4 then
            local length = custom_uint(reader, 4)
            proto.constants[i] = reader:bytes(length)
        else error("unknown Hercules VM constant tag", 0) end
    end
    for _, inst in ipairs(proto.code) do
        -- The VM runtime stores constants in a zero-based table.
        if inst.g then inst.D = proto.constants[inst.F + 1]
        else
            if inst.s then inst.L = proto.constants[inst.B - 255] end
            if inst.a then inst.R = proto.constants[inst.C - 255] end
        end
    end
    local proto_count = custom_uint(reader, 4)
    for i = 1, proto_count do proto.protos[i] = read_custom_function(reader) end
    return proto
end

function Bytecode.decode_vm(encoded, charset)
    if type(encoded) ~= "string" or type(charset) ~= "string" or #charset == 0 then return nil end
    local lookup = {}
    for i = 1, #charset do lookup[charset:sub(i, i)] = i - 1 end
    local decoded = {}
    for group in encoded:gmatch("([^_]+)") do
        local value = 0
        for i = 1, #group do
            local digit = lookup[group:sub(i, i)]
            if not digit then return nil end
            value = value * #charset + digit
            if value > 255 then return nil end
        end
        decoded[#decoded + 1] = string.char(value)
    end
    local serialized = table.concat(decoded)
    if #serialized % 2 ~= 0 then return nil end
    local bytes = {}
    for i = 1, #serialized, 2 do
        if serialized:sub(i + 1, i + 1) ~= "\\" then return nil end
        bytes[#bytes + 1] = string.char(serialized:byte(i))
    end
    local ok, proto = pcall(function() return read_custom_function(custom_reader(table.concat(bytes))) end)
    if not ok then return nil end
    return proto
end

local function literal_tokens(source)
    local ok, tokens = pcall(function() return Lexer.new(source):all() end)
    if not ok then return nil end
    return tokens
end

function Bytecode.extract_vm_from_source(source)
    local tokens = literal_tokens(source)
    if not tokens then return nil end
    for i = 1, #tokens - 4 do
        if tokens[i].type == "name" and tokens[i].value == "BcToState"
            and tokens[i + 1].value == "(" and tokens[i + 2].type == "string"
            and tokens[i + 3].value == "," and tokens[i + 4].type == "string" then
            local proto = Bytecode.decode_vm(tokens[i + 2].value, tokens[i + 4].value)
            if proto then return proto end
        end
    end
    return nil
end

local function walk_protos(proto, callback)
    callback(proto)
    for _, child in ipairs(proto.protos or {}) do walk_protos(child, callback) end
end

function Bytecode.extract_vm_from_chunk(root)
    local strings, charsets = {}, {}
    walk_protos(root, function(proto)
        for _, value in ipairs(proto.constants or {}) do
            if type(value) == "string" then
                strings[#strings + 1] = value
                if #value == 94 then
                    local seen, valid = {}, true
                    for i = 1, #value do
                        local byte = value:byte(i)
                        if byte < 1 or byte > 94 or seen[byte] then valid = false; break end
                        seen[byte] = true
                    end
                    if valid then charsets[#charsets + 1] = value end
                end
            end
        end
    end)
    -- Usually there is one charset and one large payload. Trying all pairs is
    -- still small for normal chunks and avoids depending on constant ordering.
    for _, charset in ipairs(charsets) do
        for _, encoded in ipairs(strings) do
            if #encoded > #charset and encoded:find("_", 1, true) then
                local proto = Bytecode.decode_vm(encoded, charset)
                if proto and #proto.code > 0 then return proto end
            end
        end
    end
    return nil
end

function Bytecode.extract_hex_wrapper(source)
    local pattern = "local%s+e%s*,%s*o%s*,%s*d%s*=%s*[\"']([0-9A-Fa-f]+)[\"']%s*,%s*(%d+)%s*,%s*{}"
    local first, last, hex, offset = source:find(pattern)
    if not first then return nil end
    offset = tonumber(offset)
    local bytes = {}
    for i = 1, #hex, 2 do
        local value = tonumber(hex:sub(i, i + 1), 16)
        bytes[#bytes + 1] = string.char((value - offset) % 256)
    end
    return table.concat(bytes), source:sub(last + 1)
end

Bytecode.OPCODES_51 = OPCODES_51
Bytecode.OPCODES_54 = OPCODES_54
Bytecode.Reader = Reader

return Bytecode

-- Public entry point for the dependency-free Hercules deobfuscator.

local Parser = require("deobfuscator/parser")
local Ast = require("deobfuscator/ast")
local Passes = require("deobfuscator/passes")
local Bytecode = require("deobfuscator/bytecode")
local VM = require("deobfuscator/vm_decompiler")

local Deobfuscator = {}

local MAX_ITERATIONS = 32

local function looks_like_source(text)
    if type(text) ~= "string" or #text == 0 then return false end
    if text:sub(1, 1) == "\27" then return false end
    -- Hercules' bytecode module calls load(code) without a chunk name, so its
    -- debug source is the source text itself (rather than @filename).
    return text:find("[%a_]") ~= nil and not text:match("^@")
end

local function source_deobfuscate(source, depth, seen)
    depth = depth or 0
    if depth > MAX_ITERATIONS then error("too many nested Hercules wrappers", 0) end
    source = Passes.strip_input(source)
    seen = seen or {}
    local current = source
    local recovered_vm = false

    -- Hercules applies its passes from the inside out.  Decode the outermost
    -- wrapper, then feed the recovered text back through the same structural
    -- passes.  A fixed point is required because a VM prototype can contain
    -- source wrappers which were themselves produced by earlier passes.
    for _ = 1, MAX_ITERATIONS do
        if seen[current] then return current end
        seen[current] = true

        local chunk_data
        if current:sub(1, 4) == "\27Lua" then
            chunk_data = current
            current = ""
        else
            chunk_data = Bytecode.extract_hex_wrapper(current)
        end

        if chunk_data then
            local ok, root = pcall(Bytecode.parse, chunk_data)
            if not ok then error("invalid Lua bytecode wrapper: " .. tostring(root), 0) end

            -- VM payloads can occur both in the outer source and in constants
            -- of the dumped chunk.  Prefer the chunk form for maximum mode.
            local vm = Bytecode.extract_vm_from_chunk(root)
            if not vm and looks_like_source(root.source) then
                vm = Bytecode.extract_vm_from_source(root.source)
            end
            if vm then
                current = VM.decompile_source(vm)
                recovered_vm = true
            elseif looks_like_source(root.source) then
                current = root.source
            else
                error("Lua bytecode has no recoverable source text; debug information was stripped", 0)
            end
        else
            -- Standalone VirtualMachine output contains the complete encoded
            -- payload in a BcToState call.  Extract it before parsing the large
            -- runtime helper.
            local vm = Bytecode.extract_vm_from_source(current)
            if vm then
                current = VM.decompile_source(vm)
                recovered_vm = true
            else
                local ok, ast = pcall(function() return Parser.new(current):parse() end)
                if not ok then
                    -- VM control-flow output is a valid fallback even when the
                    -- source parser does not understand a particular construct.
                    if recovered_vm then return current end
                    error("could not parse Lua source: " .. tostring(ast), 0)
                end
                local simplified_ok, simplified = pcall(function() return Passes.simplify(ast) end)
                if not simplified_ok then
                    if recovered_vm then return current end
                    error("could not simplify Lua source: " .. tostring(simplified), 0)
                end
                local printed = Ast.print(simplified)
                if printed == current then return current end
                current = printed
            end
        end
    end
    error("too many nested Hercules wrappers", 0)
end

function Deobfuscator.deobfuscate(source)
    if type(source) ~= "string" then error("source must be a string", 0) end
    return source_deobfuscate(source)
end

function Deobfuscator.deobfuscate_file(path)
    local file, err = io.open(path, "rb")
    if not file then return nil, err end
    local source = file:read("*a")
    file:close()
    local ok, result = pcall(Deobfuscator.deobfuscate, source)
    if not ok then return nil, result end
    return result
end

return Deobfuscator

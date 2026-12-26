#!/usr/bin/env lua
-- Command-line interface: lua deobfuscator/cli.lua input.lua [-o output.lua]

local script_path = arg and arg[0] or "deobfuscator/cli.lua"
local script_dir = script_path:match("^(.*)/[^/]*$") or "."
local root = script_dir == "." and "." or script_dir .. "/.."
package.path = root .. "/?.lua;" .. root .. "/?/init.lua;" .. package.path

local Deobfuscator = require("deobfuscator/init")
local Parser = require("deobfuscator/parser")

local function usage()
    print("Usage: lua deobfuscator/cli.lua <obfuscated.lua> [-o <deobfuscated.lua>] [--check]")
    print("       lua deobfuscator/cli.lua - [-o <deobfuscated.lua>]   (read stdin)")
    print("The input is parsed and decoded only; it is never executed.")
end

local input, output, check = nil, nil, false
local i = 1
while i <= #arg do
    local value = arg[i]
    if value == "-h" or value == "--help" then usage(); return
    elseif value == "-o" or value == "--output" then
        output = arg[i + 1]; i = i + 1
        if not output then print("error: -o requires a path"); os.exit(2) end
    elseif value == "--check" then check = true
    elseif value == "--" then
        i = i + 1
        if i <= #arg and not input then input = arg[i] end
    elseif value:sub(1, 1) == "-" and value ~= "-" then
        print("error: unknown option " .. value); usage(); os.exit(2)
    elseif not input then input = value
    else
        print("error: more than one input file"); os.exit(2)
    end
    i = i + 1
end

if not input then usage(); os.exit(2) end

local source
if input == "-" then
    source = io.read("*a")
else
    local file, err = io.open(input, "rb")
    if not file then print("error: " .. tostring(err)); os.exit(1) end
    source = file:read("*a")
    file:close()
end

local ok, result = pcall(Deobfuscator.deobfuscate, source)
if not ok then print("error: " .. tostring(result)); os.exit(1) end

if check then
    local chunk, err = load(result, "=deobfuscated", "t")
    if not chunk then
        -- Luau annotations and compound assignments are accepted by the
        -- deobfuscator's parser but are not valid input to Lua's `load`.
        local parse_ok, parse_err = pcall(function() Parser.new(result):parse() end)
        if not parse_ok then
            print("error: generated Lua is invalid: " .. tostring(err) .. "; " .. tostring(parse_err))
            os.exit(1)
        end
    end
end

if not output then
    if input == "-" then output = "deobfuscated.lua"
    else output = input:gsub("%.luau$", "_deobfuscated.lua"):gsub("%.lua$", "_deobfuscated.lua") end
    if output == input then output = input .. ".deobfuscated.lua" end
end

local file, err = io.open(output, "wb")
if not file then print("error: " .. tostring(err)); os.exit(1) end
file:write(result)
file:close()
print(output)

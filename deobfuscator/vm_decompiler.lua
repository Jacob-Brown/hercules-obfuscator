-- Decompiler for the instruction stream emitted by Hercules' VirtualMachine
-- module.  The VM uses the Lua 5.1 opcode numbering, but its serialized
-- instructions carry explicit operand modes.  This module never executes the
-- input; it translates those instructions into Lua AST nodes.

local Ast = require("deobfuscator/ast")
local Cleanup = require("deobfuscator/vm_cleanup")

local VM = {}

local function node(tag, fields)
    local n = { tag = tag }
    for k, v in pairs(fields or {}) do n[k] = v end
    return n
end

local function name(value) return node("name", { name = value }) end
local function reg(value) return name("r" .. tostring(value)) end
local function literal(value)
    if value == nil then return node("literal", { value = nil }) end
    if type(value) == "boolean" then return node("literal", { value = value }) end
    if type(value) == "number" then return node("number", { value = value }) end
    if type(value) == "string" then return node("string", { value = value }) end
    return node("literal", { value = nil })
end

local function unary(op, operand) return node("unary", { operator = op, operand = operand }) end
local function binary(op, left, right) return node("binary", { operator = op, left = left, right = right }) end
local function index(object, key)
    if key.tag == "string" and key.value:match("^[%a_][%w_]*$") then
        key.raw = nil
    end
    return node("index", { object = object, key = key })
end
local function call(func, args) return node("call", { func = func, args = args or {} }) end
local function method_call(object, method, args)
    return node("method_call", { object = object, method = method, args = args or {} })
end
local function assign(targets, values, operator)
    return node("assignment", { targets = targets, values = values, operator = operator or "=" })
end
local function expr_statement(expression) return node("expression", { expression = expression }) end
local function return_statement(values) return node("return", { values = values or {} }) end
local function label(pc) return node("label", { name = "L" .. tostring(pc) }) end
local function goto_stmt(pc) return node("goto", { name = "L" .. tostring(pc) }) end
local function if_statement(condition, body, otherwise)
    return node("if", { clauses = { { condition = condition, body = body } }, otherwise = otherwise })
end

local ARITH = {
    [12] = "+", [13] = "-", [14] = "*", [15] = "/", [16] = "%", [17] = "^",
}
local COMPARE = { [23] = "==", [24] = "<", [25] = "<=" }

local function is_name_expression(n)
    return n and (n.tag == "name" or n.tag == "index" or n.tag == "call" or n.tag == "method_call")
end

local function truth_expr(n)
    -- A condition in Lua already has the required truthiness semantics.
    return n
end

local function not_expr(n)
    if n.tag == "unary" and n.operator == "not" then return n.operand end
    return unary("not", n)
end

local function bool_comparison(left, op, right, wanted)
    local value = binary(op, left, right)
    if wanted then return value end
    return not_expr(value)
end

local function safe_number(value)
    if type(value) == "number" and value == value and value ~= math.huge and value ~= -math.huge
        and value % 1 == 0 and math.abs(value) < 1e15 then
        return math.tointeger and math.tointeger(value) or value
    end
    return value
end

local function constant(value) return literal(safe_number(value)) end

local FunctionCompiler = {}
FunctionCompiler.__index = FunctionCompiler

function FunctionCompiler.new(owner, proto, upvalues)
    owner = owner or {}
    owner.next_id = (owner.next_id or -1) + 1
    local self = setmetatable({
        owner = owner, proto = proto, upvalues = upvalues or {}, namespace = owner.next_id,
        code = proto.code or {}, constants = proto.constants or {},
        statements = {}, pc = 1, maxreg = 0,
        temp_names = {}, temp_used = 0, last_multi = nil, current_multi = nil,
        snapshot_names = {}, snapshot_used = 0, table_builders = {}, extended_tables = {},
    }, FunctionCompiler)
    -- Reserve temporaries before the first label so goto cannot jump into
    -- the scope of a local declared in the middle of the instruction stream.
    for _, ins in ipairs(self.code) do
        if ins.op == 28 and ins.C == 0 then
            self.temp_names[#self.temp_names + 1] = "__multi" .. tostring(self.namespace) .. "_" .. tostring(#self.temp_names + 1)
        end
    end
    -- Find constructors with more than one flush.  The backward pass records
    -- the number of SETLIST instructions before the next NEWTABLE for the same
    -- register; the forward pass then reserves snapshots only in those ranges.
    local flush_counts = {}
    for pc = #self.code, 1, -1 do
        local ins = self.code[pc]
        local a = ins.A or 0
        if ins.op == 10 then
            self.extended_tables[pc] = (flush_counts[a] or 0) > 0
            flush_counts[a] = 0
        elseif ins.op == 34 then
            flush_counts[a] = (flush_counts[a] or 0) + 1
        end
    end
    local snapshot_budget = 0
    local active_extended = {}
    for pc, ins in ipairs(self.code) do
        local a = ins.A or 0
        if ins.op == 10 then
            active_extended[a] = self.extended_tables[pc] or false
        elseif active_extended[a] then
            if ins.op == 9 then
                snapshot_budget = snapshot_budget + 2
            elseif ins.op == 34 then
                local count = ins.B or 0
                if count == 0 then count = math.max(0, (self.proto.maxstack or 1) - a - 1) end
                snapshot_budget = snapshot_budget + count
            end
        end
    end
    for i = 1, snapshot_budget do
        self.snapshot_names[#self.snapshot_names + 1] =
            "__table_snapshot_" .. tostring(self.namespace) .. "_" .. tostring(i)
    end
    return self
end

function FunctionCompiler:reg(value)
    return name("r" .. tostring(self.namespace) .. "_" .. tostring(value))
end

function FunctionCompiler:register_count()
    -- maxstack is part of every valid Hercules prototype.  A is also checked
    -- defensively for hand-produced chunks; RK constant bits are deliberately
    -- not treated as register numbers here.
    local count = math.max(self.proto.maxstack or 0, self.proto.numparams or 0, 1)
    for _, ins in ipairs(self.code) do
        if ins.A then count = math.max(count, ins.A + 1) end
    end
    return count
end

function FunctionCompiler:operand(ins, which)
    local is_constant = which == "B" and ins.s or which == "C" and ins.a
    if is_constant then
        local value = which == "B" and ins.L or ins.R
        return constant(value)
    end
    local value = which == "B" and ins.B or ins.C
    return self:reg(value or 0)
end

function FunctionCompiler:upvalue(index_value)
    local value = self.upvalues[index_value + 1]
    if value then return value end
    -- A missing binding is unusual for valid Hercules output.  Keeping an
    -- explicit name makes the resulting chunk inspectable rather than silently
    -- dropping the access.
    return name("_upvalue_" .. tostring(index_value))
end

function FunctionCompiler:emit(statement) self.statements[#self.statements + 1] = statement end

function FunctionCompiler:emit_register_write(destination, expression)
    self:emit(assign({ self:reg(destination) }, { expression }))
end

function FunctionCompiler:new_temp()
    self.temp_used = self.temp_used + 1
    return self.temp_names[self.temp_used] or ("__multi" .. tostring(self.namespace) .. "_" .. tostring(self.temp_used))
end

function FunctionCompiler:new_snapshot()
    self.snapshot_used = self.snapshot_used + 1
    return self.snapshot_names[self.snapshot_used]
        or ("__table_snapshot_" .. tostring(self.namespace) .. "_" .. tostring(self.snapshot_used))
end

function FunctionCompiler:snapshot(expression)
    if expression.tag == "number" or expression.tag == "string" or expression.tag == "literal" then
        return expression
    end
    local temp = self:new_snapshot()
    self:emit(assign({ name(temp) }, { expression }))
    return name(temp)
end

function FunctionCompiler:table_has_multiple_flushes(pc, a)
    return self.extended_tables[pc] == true
end

function FunctionCompiler:table_constructor(builder)
    local fields = {}
    for _, field in ipairs(builder.entries or {}) do
        fields[#fields + 1] = { kind = field.kind, key = field.key, value = field.value }
    end
    return node("table", { fields = fields, preserve_order = true })
end

function FunctionCompiler:pack(expression)
    return call(index(name("table"), node("string", { value = "pack" })), { expression })
end

function FunctionCompiler:unpack(temp)
    return call(index(name("table"), node("string", { value = "unpack" })), {
        name(temp), constant(1), index(name(temp), node("string", { value = "n" })),
    })
end

function FunctionCompiler:emit_call(ins, tail)
    local first = ins.A or 0
    local args = {}
    local multi = self.current_multi
    if ins.B == 0 and multi and first < multi.base then
        for r = first + 1, multi.base - 1 do args[#args + 1] = self:reg(r) end
        args[#args + 1] = self:unpack(multi.temp)
    else
        local last
        if ins.B == 0 then last = self:register_count() - 1
        else last = first + math.max(0, (ins.B or 1) - 1) end
        for r = first + 1, last do args[#args + 1] = self:reg(r) end
    end
    local expression = call(self:reg(first), args)
    if tail then
        self:emit(node("do", { body = { return_statement({ expression }) } }))
        return
    end
    if ins.C == 0 then
        local temp = self:new_temp()
        self:emit(assign({ name(temp) }, { self:pack(expression) }))
        local targets, values = {}, {}
        for r = first, self:register_count() - 1 do
            targets[#targets + 1] = self:reg(r)
            values[#values + 1] = index(name(temp), constant(r - first + 1))
        end
        if #targets > 0 then self:emit(assign(targets, values)) end
        self.last_multi = { base = first, temp = temp }
        return
    end
    local results = math.max(0, (ins.C or 1) - 1)
    if results == 0 then
        self:emit(expr_statement(expression))
    elseif results == 1 then
        self:emit_register_write(first, expression)
    else
        local targets = {}
        for r = first, first + results - 1 do targets[#targets + 1] = self:reg(r) end
        self:emit(assign(targets, { expression }))
    end
end

function FunctionCompiler:emit_return(ins)
    local first = ins.A or 0
    local values = {}
    local multi = self.current_multi
    if ins.B == 0 and multi and first <= multi.base then
        for r = first, multi.base - 1 do values[#values + 1] = self:reg(r) end
        values[#values + 1] = self:unpack(multi.temp)
    else
        local count
        if ins.B == 0 then count = math.max(0, self:register_count() - first)
        else count = math.max(0, (ins.B or 1) - 1) end
        for r = first, first + count - 1 do values[#values + 1] = self:reg(r) end
    end
    self:emit(node("do", { body = { return_statement(values) } }))
end

function FunctionCompiler:closure_bindings(ins, pc)
    local child = self.proto.protos[(ins.F or ins.Bx or 0) + 1]
    local bindings = {}
    if not child then return child, bindings, 0 end
    local count = child.nups or 0
    for i = 0, count - 1 do
        local pseudo = self.code[pc + 1 + i]
        if pseudo and pseudo.op == 0 then
            bindings[i + 1] = self:reg(pseudo.B or 0)
        elseif pseudo and pseudo.op == 4 then
            bindings[i + 1] = self:upvalue(pseudo.B or 0)
        else
            bindings[i + 1] = name("_upvalue_" .. tostring(i))
        end
    end
    return child, bindings, count
end

function FunctionCompiler:emit_closure(ins, pc)
    local child, bindings, count = self:closure_bindings(ins, pc)
    if not child then
        self:emit_register_write(ins.A or 0, literal(nil))
        return count
    end
    local compiler = FunctionCompiler.new(self.owner, child, bindings)
    local body = compiler:compile()
    local params = {}
    for i = 0, math.max(0, child.numparams or 0) - 1 do params[#params + 1] = compiler:reg(i).name end
    local has_vararg = false
    for _, pseudo in ipairs(child.code or {}) do if pseudo.op == 37 then has_vararg = true; break end end
    if has_vararg then params[#params + 1] = "..." end
    local func = node("function", { params = params, vararg = has_vararg, body = body.body or body })
    self:emit_register_write(ins.A or 0, func)
    return count
end

function FunctionCompiler:conditional_jump(ins, pc)
    local next_ins = self.code[pc + 1]
    local displacement = next_ins and next_ins.sBx or 0
    local target = pc + 2 + displacement
    local condition
    if COMPARE[ins.op] then
        local left, right = self:operand(ins, "B"), self:operand(ins, "C")
        condition = bool_comparison(left, COMPARE[ins.op], right, (ins.A or 0) ~= 0)
    elseif ins.op == 26 then -- TEST
        if (ins.C or 0) == 0 then condition = not_expr(self:reg(ins.A or 0))
        else condition = self:reg(ins.A or 0) end
    elseif ins.op == 27 then -- TESTSET
        if (ins.C or 0) == 0 then condition = not_expr(self:reg(ins.B or 0))
        else condition = self:reg(ins.B or 0) end
    else
        return nil
    end
    local body = {}
    if ins.op == 27 then body[#body + 1] = assign({ self:reg(ins.A or 0) }, { self:reg(ins.B or 0) }) end
    body[#body + 1] = goto_stmt(target)
    self:emit(if_statement(truth_expr(condition), body))
    -- Both outcomes consume the following JMP instruction.
    self:emit(goto_stmt(pc + 2))
end

function FunctionCompiler:instruction_accesses_table(ins, pc, target)
    local op = ins.op
    if op == 10 then return false end -- a new constructor replaces this register
    if (op == 9 or op == 34) and (ins.A or 0) == target then return false end
    -- Control flow ends the straight-line constructor region.  In particular,
    -- a table created before a loop must not have each loop mutation folded
    -- into a fresh constructor.
    if op == 22 or (op >= 23 and op <= 27) or (op >= 31 and op <= 33) then return true end
    if (ins.A or 0) == target then return true end

    if op == 3 then -- LOADNIL writes a register range
        local first, last = ins.A or 0, ins.B or ins.A or 0
        if target >= first and target <= last then return true end
    elseif op == 11 then -- SELF writes A and A+1
        if target == (ins.A or 0) + 1 then return true end
    elseif op == 21 then -- CONCAT reads a register range
        local first, last = ins.B or 0, ins.C or ins.B or 0
        if target >= first and target <= last then return true end
    elseif op == 28 or op == 29 then -- CALL/TAILCALL function and arguments
        local first = ins.A or 0
        local last = ins.B == 0 and self:register_count() - 1
            or first + math.max(0, (ins.B or 1) - 1)
        if target >= first and target <= last then return true end
    elseif op == 30 then -- RETURN reads a register range
        local first = ins.A or 0
        local count = ins.B == 0 and math.max(0, self:register_count() - first)
            or math.max(0, (ins.B or 1) - 1)
        if target >= first and target < first + count then return true end
    elseif op == 37 then -- VARARG writes a register range
        local first = ins.A or 0
        local count = ins.B == 0 and math.max(0, self:register_count() - first)
            or math.max(0, ins.B or 0)
        if target >= first and target < first + count then return true end
    elseif op ~= 34 then
        if not ins.s and ins.B == target then return true end
        if not ins.a and ins.C == target then return true end
    end

    if op == 36 then -- CLOSURE pseudo-instructions bind captured registers
        local child = self.proto.protos[(ins.F or ins.Bx or 0) + 1]
        for i = 0, (child and child.nups or 0) - 1 do
            local pseudo = self.code[pc + 1 + i]
            if pseudo and pseudo.op == 0 and (pseudo.B or 0) == target then return true end
        end
    end
    return false
end

function FunctionCompiler:compile_instruction(ins, pc)
    -- A read or overwrite of a table register outside SETTABLE/SETLIST means
    -- that the constructor is over (or the register has been reused).  Stop
    -- folding later mutations into that constructor.
    local finished = {}
    for key in pairs(self.table_builders) do
        local target = tonumber(key)
        if target and self:instruction_accesses_table(ins, pc, target) then
            finished[#finished + 1] = key
        end
    end
    for _, key in ipairs(finished) do self.table_builders[key] = nil end

    local op = ins.op
    if op == 0 then -- MOVE
        self:emit_register_write(ins.A or 0, self:reg(ins.B or 0))
    elseif op == 1 then -- LOADK
        self:emit_register_write(ins.A or 0, constant(ins.D))
    elseif op == 2 then -- LOADBOOL
        self:emit_register_write(ins.A or 0, literal((ins.B or 0) ~= 0))
        if (ins.C or 0) ~= 0 then self:emit(goto_stmt(pc + 2)) end
    elseif op == 3 then -- LOADNIL
        local targets, values = {}, {}
        for r = ins.A or 0, ins.B or (ins.A or 0) do
            targets[#targets + 1] = self:reg(r); values[#values + 1] = literal(nil)
        end
        self:emit(assign(targets, values))
    elseif op == 4 then -- GETUPVAL
        self:emit_register_write(ins.A or 0, self:upvalue(ins.B or 0))
    elseif op == 5 then -- GETGLOBAL
        local key = constant(ins.D)
        self:emit_register_write(ins.A or 0, index(name("_G"), key))
    elseif op == 6 then -- GETTABLE
        self:emit_register_write(ins.A or 0, index(self:reg(ins.B or 0), self:operand(ins, "C")))
    elseif op == 7 then -- SETGLOBAL
        self:emit(assign({ index(name("_G"), constant(ins.D)) }, { self:reg(ins.A or 0) }))
    elseif op == 8 then -- SETUPVAL
        self:emit(assign({ self:upvalue(ins.B or 0) }, { self:reg(ins.A or 0) }))
    elseif op == 9 then -- SETTABLE
        local a = ins.A or 0
        local key = self:operand(ins, "B")
        local value = self:operand(ins, "C")
        local builder = self.table_builders[tostring(a)]
        local handled = false
        if builder and builder.extended then
            local kind = key.tag == "string" and key.value:match("^[%a_][%w_]*$") and "name" or "computed"
            builder.entries[#builder.entries + 1] = {
                kind = kind, key = self:snapshot(key), value = self:snapshot(value),
            }
            self:emit(assign({ self:reg(a) }, { self:table_constructor(builder) }))
            handled = true
        elseif builder then
            local kind = key.tag == "string" and key.value:match("^[%a_][%w_]*$") and "name" or "computed"
            builder.others[#builder.others + 1] = { kind = kind, key = key, value = value }
        end
        if not handled then self:emit(assign({ index(self:reg(a), key) }, { value })) end
    elseif op == 10 then -- NEWTABLE
        local a = ins.A or 0
        self.table_builders[tostring(a)] = {
            arrays = {}, others = {}, entries = {}, dynamic = false,
            extended = self:table_has_multiple_flushes(pc, a),
        }
        self:emit_register_write(a, node("table", { fields = {} }))
    elseif op == 11 then -- SELF
        self:emit_register_write((ins.A or 0) + 1, self:reg(ins.B or 0))
        self:emit_register_write(ins.A or 0, index(self:reg(ins.B or 0), self:operand(ins, "C")))
    elseif ARITH[op] then
        self:emit_register_write(ins.A or 0, binary(ARITH[op], self:operand(ins, "B"), self:operand(ins, "C")))
    elseif op == 18 then -- UNM
        self:emit_register_write(ins.A or 0, unary("-", self:reg(ins.B or 0)))
    elseif op == 19 then -- NOT
        self:emit_register_write(ins.A or 0, not_expr(self:reg(ins.B or 0)))
    elseif op == 20 then -- LEN
        self:emit_register_write(ins.A or 0, unary("#", self:reg(ins.B or 0)))
    elseif op == 21 then -- CONCAT
        local value = self:reg(ins.B or 0)
        for r = (ins.B or 0) + 1, ins.C or (ins.B or 0) do value = binary("..", value, self:reg(r)) end
        self:emit_register_write(ins.A or 0, value)
    elseif op == 22 then -- JMP
        self:emit(goto_stmt(pc + 1 + (ins.sBx or 0)))
    elseif COMPARE[op] or op == 26 or op == 27 then
        self:conditional_jump(ins, pc)
    elseif op == 28 then -- CALL
        self:emit_call(ins, false)
    elseif op == 29 then -- TAILCALL
        self:emit_call(ins, true)
    elseif op == 30 then -- RETURN
        self:emit_return(ins)
    elseif op == 31 then -- FORLOOP
        local a = ins.A or 0
        local next_value = binary("+", self:reg(a), self:reg(a + 2))
        local limit = self:reg(a + 1)
        local step = self:reg(a + 2)
        local continues = binary("<=", next_value, limit)
        -- The VM chooses the direction using the sign of the step.  Keep the
        -- runtime test explicit so negative steps remain correct.
        continues = node("binary", {
            operator = "and", left = binary(">=", step, literal(0)),
            right = continues,
        })
        local negative = node("binary", {
            operator = "and", left = binary("<", step, literal(0)),
            right = binary(">=", next_value, limit),
        })
        continues = node("binary", { operator = "or", left = continues, right = negative })
        local target = pc + 1 + (ins.sBx or 0)
        local body = {
            assign({ self:reg(a), self:reg(a + 3) }, { next_value, next_value }),
            goto_stmt(target),
        }
        self:emit(if_statement(continues, body))
    elseif op == 32 then -- FORPREP
        local a = ins.A or 0
        self:emit(assign({ self:reg(a) }, { binary("-", self:reg(a), self:reg(a + 2)) }))
        self:emit(goto_stmt(pc + 1 + (ins.sBx or 0)))
    elseif op == 33 then -- TFORLOOP
        local a = ins.A or 0
        local count = ins.C or 1
        local targets, values = {}, {}
        for i = 0, math.max(0, count - 1) do
            targets[#targets + 1] = self:reg(a + 3 + i)
            values[#values + 1] = i == 0 and call(self:reg(a), { self:reg(a + 1), self:reg(a + 2) }) or nil
        end
        -- Use one call on the right-hand side for all results.
        values = { call(self:reg(a), { self:reg(a + 1), self:reg(a + 2) }) }
        self:emit(assign(targets, values))
        local next_ins = self.code[pc + 1]
        local target = pc + 2 + (next_ins and next_ins.sBx or 0)
        self:emit(if_statement(binary("~=", self:reg(a + 3), literal(nil)), {
            assign({ self:reg(a + 2) }, { self:reg(a + 3) }), goto_stmt(target),
        }))
        self:emit(goto_stmt(pc + 2))
    elseif op == 34 then -- SETLIST
        local a, count, base = ins.A or 0, ins.B or 0, ins.C or 0
        local skipped = 0
        if base == 0 then
            -- For large table constructors the following instruction carries
            -- the flush number in its raw data field; it is not a jump.
            local data = self.code[pc + 1]
            if not data then error("VM SETLIST is missing its extended flush instruction", 0) end
            base = data.m or 0
            skipped = 1
        end
        local offset = (base - 1) * 50
        local builder = self.table_builders[tostring(a)]
        local multi
        if count == 0 then
            -- B=0 means that the preceding CALL/VARARG supplied a variable
            -- number of values.  Hercules' compiler emits that call immediately
            -- before SETLIST, so its packed results are available here.
            multi = self.current_multi
            if not multi or not multi.temp then
                error("VM SETLIST B=0 has no preceding multi-return value", 0)
            end
        end
        local fixed = count > 0 and count or math.max(0, multi.base - (a + 1))

        if builder and builder.extended then
            -- Each flush reuses the same registers.  Snapshot every fixed
            -- field before a later instruction can overwrite it, and retain
            -- the fields in source order for the final constructor.
            for i = 1, fixed do
                builder.entries[#builder.entries + 1] = {
                    kind = "array", value = self:snapshot(self:reg(a + i)),
                }
            end
            if count == 0 then
                builder.entries[#builder.entries + 1] = {
                    kind = "array", value = self:unpack(multi.temp), multret = true,
                }
            end
            self:emit(assign({ self:reg(a) }, { self:table_constructor(builder) }))
            return skipped
        end

        if builder and not builder.dynamic then
            -- Reconstruct the constructor rather than assigning fields one by
            -- one.  The distinction is observable for nil holes: Lua preallocates
            -- a constructor's array part, while sequential assignments can give
            -- a different length border.
            for i = 1, fixed do
                builder.arrays[#builder.arrays + 1] = self:reg(a + i)
            end
            local dynamic_field
            if count == 0 then
                local temp = name(multi.temp)
                dynamic_field = {
                    kind = "array",
                    value = call(index(name("table"), node("string", { value = "unpack" })), {
                        temp, constant(1), index(temp, node("string", { value = "n" })),
                    }),
                }
                builder.dynamic = true
            end
            local fields = {}
            for _, value in ipairs(builder.arrays) do
                fields[#fields + 1] = { kind = "array", value = value }
            end
            for _, field in ipairs(builder.others) do fields[#fields + 1] = field end
            -- A multret expression must be the last field in a Lua constructor.
            if dynamic_field then fields[#fields + 1] = dynamic_field end
            self:emit(assign({ self:reg(a) }, { node("table", { fields = fields }) }))
            return skipped
        end

        if count > 0 then
            local targets, values = {}, {}
            for i = 1, count do
                targets[#targets + 1] = index(self:reg(a), constant(offset + i))
                values[#values + 1] = self:reg(a + i)
            end
            self:emit(assign(targets, values))
        elseif count == 0 then
            if fixed > 0 then
                local targets, values = {}, {}
                for i = 1, fixed do
                    targets[#targets + 1] = index(self:reg(a), constant(offset + i))
                    values[#values + 1] = self:reg(a + i)
                end
                self:emit(assign(targets, values))
            end
            local temp = name(multi.temp)
            local loop_name = "__setlist_" .. tostring(self.namespace) .. "_" .. tostring(pc)
            local loop_var = name(loop_name)
            local key = binary("+", constant(offset + fixed), loop_var)
            self:emit(node("numeric_for", {
                name = loop_name,
                initial = constant(1),
                limit = index(temp, node("string", { value = "n" })),
                body = {
                    assign({ index(self:reg(a), key) }, { index(temp, loop_var) }),
                },
            }))
        end
        return skipped
    elseif op == 35 then -- CLOSE (Lua owns upvalue closing)
        -- no source-level operation needed
    elseif op == 36 then -- CLOSURE
        return self:emit_closure(ins, pc)
    elseif op == 37 then -- VARARG
        local a, count = ins.A or 0, ins.C or 1
        if count == 0 then count = math.max(0, self:register_count() - a) end
        if count > 0 then
            local targets = {}
            for r = a, a + count - 1 do targets[#targets + 1] = self:reg(r) end
            self:emit(assign(targets, { node("vararg", {}) }))
        end
    else
        self:emit(expr_statement(node("name", { name = "-- unsupported VM opcode " .. tostring(op) })))
    end
    return 0
end

function FunctionCompiler:is_linear()
    for _, ins in ipairs(self.code) do
        local op = ins.op
        if op == 2 and (ins.C or 0) ~= 0 then return false end
        if op == 22 or (op >= 23 and op <= 27) or (op >= 31 and op <= 33) then return false end
        if op == 34 and ((ins.B or 0) == 0 or (ins.C or 0) == 0) then return false end
    end
    return true
end

function FunctionCompiler:local_names()
    local names = {}
    local count = self:register_count()
    local params_count = math.max(0, self.proto.numparams or 0)
    for r = 0, params_count - 1 do names[#names + 1] = self:reg(r).name end
    for r = params_count, count - 1 do names[#names + 1] = self:reg(r).name end
    for _, temp in ipairs(self.temp_names) do names[#names + 1] = temp end
    for _, temp in ipairs(self.snapshot_names) do names[#names + 1] = temp end
    return names
end

function FunctionCompiler:compile_linear()
    local count = self:register_count()
    local params_count = math.max(0, self.proto.numparams or 0)
    local declarations = {}
    for r = params_count, count - 1 do declarations[#declarations + 1] = self:reg(r).name end
    for _, temp in ipairs(self.temp_names) do declarations[#declarations + 1] = temp end
    for _, temp in ipairs(self.snapshot_names) do declarations[#declarations + 1] = temp end
    if #declarations > 0 then self:emit(node("local", { names = declarations })) end

    local pc = 1
    local total = #self.code
    while pc <= total do
        local ins = self.code[pc]
        self.current_multi = self.last_multi
        self.last_multi = nil
        local skipped = self:compile_instruction(ins, pc)
        self.current_multi = nil
        if ins.op == 29 or ins.op == 30 then break end -- unreachable trailing returns
        pc = pc + 1 + (skipped or 0)
    end
    self.statements = Cleanup.optimize(self.statements, self:local_names())
    return node("block", { body = self.statements })
end

function FunctionCompiler:compile()
    if self:is_linear() then return self:compile_linear() end
    local count = self:register_count()
    local params_count = math.max(0, self.proto.numparams or 0)
    local declarations = {}
    for r = params_count, count - 1 do declarations[#declarations + 1] = self:reg(r).name end
    for _, temp in ipairs(self.temp_names) do declarations[#declarations + 1] = temp end
    for _, temp in ipairs(self.snapshot_names) do declarations[#declarations + 1] = temp end
    if #declarations > 0 then self:emit(node("local", { names = declarations })) end

    local total = #self.code
    local metadata = {}
    for pc = 1, total do
        if metadata[pc] then
            -- CLOSURE's following pseudo-instructions describe upvalue bindings;
            -- they are not executable source statements.  Retain a harmless label
            -- and jump only for defensive handling of hand-crafted jump targets.
            self:emit(label(pc))
            self:emit(goto_stmt(pc + 1))
        else
            self:emit(label(pc))
            local ins = self.code[pc]
            self.current_multi = self.last_multi
            self.last_multi = nil
            local skipped = self:compile_instruction(ins, pc)
            self.current_multi = nil
            if skipped > 0 then
                self:emit(goto_stmt(pc + 1 + skipped))
                for i = 1, skipped do metadata[pc + i] = true end
            end
        end
    end
    self:emit(label(total + 1))
    return node("block", { body = self.statements })
end

function VM.decompile(proto)
    local owner = {}
    local compiler = FunctionCompiler.new(owner, proto, {})
    local result = compiler:compile()
    Cleanup.normalize_character_escapes(result)
    return result
end

function VM.decompile_source(proto)
    return Ast.print(VM.decompile(proto))
end

VM.node = node
VM.reg = reg
VM.constant = constant
VM.index = index
VM.call = call
VM.binary = binary
VM.unary = unary
VM.assign = assign
VM.expr_statement = expr_statement
VM.return_statement = return_statement

return VM

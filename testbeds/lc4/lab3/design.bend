# testbeds/lc4/lab3/design.bend: the CIS 371 lab 3 single-cycle LC4
# processor (Justin Duhamel, Daniel Pfrommer), in the hw DSL.
#
# A port of the lab's Verilog, module by module, one Bend def each:
#
#   cla16, gp4             a 16-bit carry-lookahead adder of 4-bit blocks
#   divider, div_iter      a 16-step restoring divider
#   alu and its units      arith, logic, compare, branch, shift, const,
#                          sharing one cla16
#   decoder                the course's decoder
#   datapath               lc4_single.v
#
# Each module's wires are prefixed with its instance name, as Verilog's
# hierarchy would name them. Unlike testbeds/lc4/single, the arithmetic is
# the lab's own: a gate-level adder, a compare that yields 1/0/-1 and an
# iterative divider. The state, the commit and the outputs are the single
# processor's (testbeds/lc4/datapath.bend).

import Base
import ../../../hdl/hw/hw.bend as H
import ../datapath.bend as P

def k16(+v: Nat) -> H.W:
  H.k(16n, v)

# x == k
def eqk(+x: H.W, +k: Nat) -> H.W:
  H.eq(x, H.k(H.width(x), k))

def bit16(i: Nat, w: H.W) -> H.W:
  H.bit(i, w)

# i[hi:0] sign-extended to 16 bits
def sx(+hi: Nat, i: H.W) -> H.W:
  H.sext(Nat.sub(15n, hi), H.bits(0n, 1n+hi, i))

# lc4_cla.v
# ---------

# gp4's block generate and propagate
type GP is Data:
  GP{g: H.W, p: H.W}

def GP.g(x: GP) -> H.W:
  match x:
    case GP{g, _}:
      g

def GP.p(x: GP) -> H.W:
  match x:
    case GP{_, p}:
      p

# the carries gp4 sends into its block's bits 1, 2, 3
type C3 is Data:
  C3{c1: H.W, c2: H.W, c3: H.W}

# gp4's gout and pout
def gp4.gp(+x: String, +g0: H.W, +g1: H.W, +g2: H.W, +g3: H.W, +p0: H.W, +p1: H.W, +p2: H.W, +p3: H.W) -> GP:
  GP{H.name(x ++ "_gout", H.any_of([g3, H.all_of([p3, g2]), H.all_of([p3, p2, g1]), H.all_of([p3, p2, p1, g0])])),
     H.name(x ++ "_pout", H.all_of([p3, p2, p1, p0]))}

# gp4's cout[2:0]
def gp4.c(+x: String, +g0: H.W, +g1: H.W, +g2: H.W, +p0: H.W, +p1: H.W, +p2: H.W, +cin: H.W) -> C3:
  C3{H.name(x ++ "_c1", H.any_of([g0, H.all_of([p0, cin])])),
     H.name(x ++ "_c2", H.any_of([g1, H.all_of([p1, g0]), H.all_of([p1, p0, cin])])),
     H.name(x ++ "_c3", H.any_of([g2, H.all_of([p2, g1]), H.all_of([p2, p1, g0]), H.all_of([p2, p1, p0, cin])]))}

# block k (bits 4k .. 4k+3) of the adder
def blk.gp(+x: String, +g: H.W, +p: H.W, +k: Nat) -> GP:
  +o = Nat.mul(4n, k)
  gp4.gp(x, bit16(o, g), bit16(1n+o, g), bit16(2n+o, g), bit16(3n+o, g), bit16(o, p), bit16(1n+o, p), bit16(2n+o, p), bit16(3n+o, p))

def blk.c(+x: String, +g: H.W, +p: H.W, +k: Nat, +cin: H.W) -> C3:
  +o = Nat.mul(4n, k)
  gp4.c(x, bit16(o, g), bit16(1n+o, g), bit16(2n+o, g), bit16(o, p), bit16(1n+o, p), bit16(2n+o, p), cin)

# the carries into a block's four bits, high first (for cats)
def carries(+cin: H.W, c: C3) -> List<&2, H.W>:
  match c:
    case C3{c1, c2, c3}:
      [c3, c2, c1, cin]

def cla16.go(+x: String, +aw: H.W, +bw: H.W, +ci: H.W, +g: H.W, +p: H.W, t: C3) -> H.W:
  match t:
    case C3{+t1, +t2, +t3}:
      +c = H.name(x ++ "_c", H.cats(List.concat(&2, H.W, [carries(t3, blk.c(x ++ "_cla3", g, p, 3n, t3)), carries(t2, blk.c(x ++ "_cla2", g, p, 2n, t2)), carries(t1, blk.c(x ++ "_cla1", g, p, 1n, t1)), carries(ci, blk.c(x ++ "_cla0", g, p, 0n, ci))])))
      H.name(x ++ "_sum", H.xor(H.xor(aw, bw), c))

# cla16: a + b + cin. g and p are a & b and a | b per bit (gp1); four gp4
# blocks give their bits' carries from their carry-in, and a fifth gp4 over
# the blocks' gout/pout gives the blocks' carry-ins.
def cla16(+x: String, a: H.W, b: H.W, cin: H.W) -> H.W:
  +aw = H.name(x ++ "_a", a)
  +bw = H.name(x ++ "_b", b)
  +ci = H.name(x ++ "_cin", cin)
  +g = H.name(x ++ "_g", H.and(aw, bw))
  +p = H.name(x ++ "_p", H.or(aw, bw))
  +q0 = blk.gp(x ++ "_cla0", g, p, 0n)
  +q1 = blk.gp(x ++ "_cla1", g, p, 1n)
  +q2 = blk.gp(x ++ "_cla2", g, p, 2n)
  cla16.go(x, aw, bw, ci, g, p, gp4.c(x ++ "_cla4", GP.g(q0), GP.g(q1), GP.g(q2), GP.p(q0), GP.p(q1), GP.p(q2), ci))

# lc4_divider.v
# -------------

# what one step of the divider passes on
type It is Data:
  It{dividend: H.W, rem: H.W, quo: H.W}

def It.rem(it: It) -> H.W:
  match it:
    case It{_, r, _}:
      r

def It.quo(it: It) -> H.W:
  match it:
    case It{_, _, q}:
      q

# lc4_divider_one_iter: shifts the dividend's top bit into the remainder,
# and subtracts the divisor when it fits (a quotient bit of 1)
def div_iter(+x: String, +dvs: H.W, it: It) -> It:
  match it:
    case It{dvd, rem, quo}:
      +dv = H.name(x ++ "_i_dividend", dvd)
      +nz = H.name(x ++ "_not_zero", H.ne(dvs, k16(0n)))
      +sr = H.name(x ++ "_shifted_remainder", (H.shl(rem, H.k(4n, 1n)) .|. H.mux(bit16(15n, dv), k16(1n), k16(0n)) : H.W))
      +sm = H.name(x ++ "_remainder_smaller", H.lt(sr, dvs))
      +sq = H.name(x ++ "_shifted_quotient", H.shl(quo, H.k(4n, 1n)))
      It{H.name(x ++ "_o_dividend", H.shl(dv, H.k(4n, 1n))),
         H.name(x ++ "_o_remainder", H.mux(nz, H.mux(sm, sr, (sr - dvs : H.W)), k16(0n))),
         H.name(x ++ "_o_quotient", H.mux(nz, H.mux(sm, sq, (sq .|. k16(1n) : H.W)), k16(0n)))}

# k more steps of the divider, the next one numbered i
def div_steps(k: Nat, +i: Nat, +x: String, +dvs: H.W, it: It) -> It:
  match k:
    case 0n:
      it
    case 1n+p:
      div_steps(p, 1n+i, x, dvs, div_iter(x ++ "_iter" ++ Nat.show(i), dvs, it))

# lc4_divider: 16 steps from a remainder and quotient of 0; the remainder
# and quotient of dividend / divisor, both 0 when the divisor is 0
def divider(+x: String, dividend: H.W, divisor: H.W) -> It:
  div_steps(16n, 0n, x, H.name(x ++ "_i_divisor", divisor), It{dividend, k16(0n), k16(0n)})

# lc4_alu.v
# ---------

# what a unit puts on the shared adder: a, b, cin
type Cla is Data:
  Cla{a: H.W, b: H.W, cin: H.W}

def cla_pick(+c: H.W, x: Cla, y: Cla) -> Cla:
  match x y:
    case Cla{a1, b1, c1} Cla{a2, b2, c2}:
      Cla{H.mux(c, a1, a2), H.mux(c, b1, b2), H.mux(c, c1, c2)}

# arith_unit's operands on the adder: rs + rt, rs + ~rt + 1, rs + sext(imm5)
def arith.cla(+i: H.W, +rs: H.W, +rt: H.W, +sub: H.W) -> Cla:
  Cla{rs, H.cond([(eqk(sub, 0n), rt), (eqk(sub, 2n), H.not(rt))], sx(4n, i)), eqk(sub, 2n)}

# arith_unit's result: MOD, MUL and DIV here, ADD/SUB/ADDI from the adder
def arith(+x: String, +rs: H.W, +rt: H.W, +sub: H.W, +is_mod: H.W, cla_out: H.W) -> H.W:
  +dv = divider(x ++ "_divider", rs, rt)
  H.name(x ++ "_out", H.cond([(is_mod, It.rem(dv)), (eqk(sub, 1n), H.name(x ++ "_mul_out", (rs * rt : H.W))), (eqk(sub, 3n), It.quo(dv))], cla_out))

def logic(+x: String, +i: H.W, +rs: H.W, +rt: H.W, +sub: H.W) -> H.W:
  +s2 = H.name(x ++ "_imm", H.bit(2n, sub))
  +other = H.name(x ++ "_other", H.mux(s2, sx(4n, i), rt))
  H.name(x ++ "_out", H.cond([(H.or(eqk(sub, 0n), s2), H.and(rs, other)), (eqk(sub, 1n), H.not(rs)), (eqk(sub, 2n), H.or(rs, other))], H.xor(rs, other)))

# compare_unit: 1, 0 or -1 as rs is above, equal to, or below the other
def compare(+x: String, +i: H.W, +rs: H.W, +rt: H.W) -> H.W:
  +sub = H.name(x ++ "_subop_code", H.bits(7n, 2n, i))
  +signed = H.name(x ++ "_is_signed", H.not(H.bit(0n, sub)))
  +other = H.name(x ++ "_other", H.mux(H.bit(1n, sub), H.mux(signed, sx(6n, i), H.zext(9n, H.bits(0n, 7n, i))), rt))
  H.name(x ++ "_out", H.mux(signed,
    H.cond([(H.sgt(rs, other), k16(1n)), (H.eq(rs, other), k16(0n))], k16(65535n)),
    H.cond([(H.gt(rs, other), k16(1n)), (H.eq(rs, other), k16(0n))], k16(65535n))))

# branch_unit's operands on the adder: pc + 1 + sext(imm9 or imm11)
def branch.cla(+i: H.W, +pc: H.W, +is_br: H.W) -> Cla:
  Cla{pc, H.mux(is_br, sx(8n, i), sx(10n, i)), H.one()}

def branch(+x: String, +i: H.W, +pc: H.W, +rs: H.W, +is_br: H.W, +is_jsr: H.W, +is_rti: H.W, +is_jmp: H.W, +cla_out: H.W) -> H.W:
  +imm = H.name(x ++ "_imm", H.bit(11n, i))
  H.name(x ++ "_out", H.cond([
    (is_br, cla_out),
    (is_jmp, H.mux(imm, cla_out, rs)),
    (is_jsr, H.mux(imm, H.cats([H.bit(15n, pc), H.bits(0n, 11n, i), H.k(4n, 0n)]), rs)),
    (is_rti, rs)], H.cats([H.one(), H.k(7n, 0n), H.bits(0n, 8n, i)])))

def shift(+x: String, +i: H.W, +rs: H.W) -> H.W:
  +amt = H.name(x ++ "_imm4", H.bits(0n, 4n, i))
  H.name(x ++ "_out", H.cond([(H.bit(4n, i), H.sshr(rs, amt)), (H.bit(5n, i), H.shr(rs, amt))], H.shl(rs, amt)))

def const(+x: String, +i: H.W, +rd: H.W) -> H.W:
  +rd_lo = H.name(x ++ "_rd_lo", H.bits(0n, 8n, rd))
  H.name(x ++ "_out", H.mux(H.bit(14n, i), H.cat(H.bits(0n, 8n, i), rd_lo), sx(8n, i)))

def alu.go(+x: String, +i: H.W, +pc: H.W, +rs: H.W, +rt: H.W, +sub: H.W, +is_mod: H.W, +arith_on: H.W, +logic_on: H.W, +cmp_on: H.W, +is_br: H.W, +is_jsr: H.W, +is_rti: H.W, +is_jmp: H.W, +branch_on: H.W, +shift_on: H.W, +mem_on: H.W, +const_on: H.W, ops: Cla) -> H.W:
  match ops:
    case Cla{a, b, c}:
      +cla_out = cla16(x ++ "_cla", a, b, c)
      H.name(x ++ "_o_result", H.cond([
        (arith_on, arith(x ++ "_arith", rs, rt, sub, is_mod, cla_out)),
        (logic_on, logic(x ++ "_logic", i, rs, rt, sub)),
        (shift_on, shift(x ++ "_shifter", i, rs)),
        (const_on, const(x ++ "_const", i, rs)),
        (cmp_on, compare(x ++ "_cmp", i, rs, rt)),
        (mem_on, cla_out),
        (branch_on, branch(x ++ "_branch", i, pc, rs, is_br, is_jsr, is_rti, is_jmp, cla_out))], k16(0n)))

# lc4_alu: the units, and one cla16 whose operands the active unit picks
def alu(+x: String, +i: H.W, +pc: H.W, +rs: H.W, +rt: H.W) -> H.W:
  +op = H.name(x ++ "_op_code", H.bits(12n, 4n, i))
  +sub = H.name(x ++ "_subop_code", H.bits(3n, 3n, i))
  +is_mod = H.name(x ++ "_is_mod", H.and(eqk(op, 10n), eqk(H.bits(4n, 2n, i), 3n)))
  +arith_on = H.name(x ++ "_arith_active", H.or(eqk(op, 1n), is_mod))
  +logic_on = H.name(x ++ "_logic_active", eqk(op, 5n))
  +cmp_on = H.name(x ++ "_cmp_active", eqk(op, 2n))
  +is_br = H.name(x ++ "_is_branch", eqk(op, 0n))
  +is_jsr = H.name(x ++ "_is_jsr", eqk(op, 4n))
  +is_rti = H.name(x ++ "_is_rti", eqk(op, 8n))
  +is_jmp = H.name(x ++ "_is_jmp", eqk(op, 12n))
  +is_trap = H.name(x ++ "_is_trap", eqk(op, 15n))
  +branch_on = H.name(x ++ "_branch_active", H.any_of([is_br, is_jsr, is_rti, is_jmp, is_trap]))
  +shift_on = H.name(x ++ "_shift_active", H.and(eqk(op, 10n), H.ne(H.bits(4n, 2n, i), H.k(2n, 3n))))
  +mem_on = H.name(x ++ "_mem_active", H.or(eqk(op, 6n), eqk(op, 7n)))
  +const_on = H.name(x ++ "_const_active", H.or(eqk(op, 9n), eqk(op, 13n)))
  alu.go(x, i, pc, rs, rt, sub, is_mod, arith_on, logic_on, cmp_on, is_br, is_jsr, is_rti, is_jmp, branch_on, shift_on, mem_on, const_on, cla_pick(arith_on, arith.cla(i, rs, rt, sub), cla_pick(branch_on, branch.cla(i, pc, is_br), Cla{rs, sx(5n, i), H.zero()})))

# lc4_decoder.v (the course's)
# ----------------------------

type Dec is Data:
  Dec{r1sel: H.W, r2sel: H.W, wsel: H.W, rf_we: H.W, nzp_we: H.W, pc1_sel: H.W, is_load: H.W, is_store: H.W, is_branch: H.W, is_control: H.W}

def decoder(+i: H.W) -> Dec:
  +op = H.name("dec_opcode", H.bits(12n, 4n, i))
  +op5 = H.name("dec_opcode5", H.bits(11n, 5n, i))
  +is_branch = H.name("dec_is_branch", H.and(eqk(op, 0n), H.ne(i, k16(0n))))
  +is_arith = H.name("dec_is_arith", eqk(op, 1n))
  +is_compare = H.name("dec_is_compare", eqk(op, 2n))
  +is_jsr = H.name("dec_is_jsr", eqk(op5, 9n))
  +is_jsrr = H.name("dec_is_jsrr", eqk(op5, 8n))
  +is_logic = H.name("dec_is_logic", eqk(op, 5n))
  +is_ldr = H.name("is_ldr", eqk(op, 6n))
  +is_str = H.name("is_str", eqk(op, 7n))
  +is_rti = H.name("dec_is_rti", eqk(op, 8n))
  +is_const = H.name("dec_is_const", eqk(op, 9n))
  +is_shift = H.name("dec_is_shift", eqk(op, 10n))
  +is_jmpr = H.name("dec_is_jmpr", eqk(op5, 24n))
  +is_jmp = H.name("dec_is_jmp", eqk(op5, 25n))
  +is_hiconst = H.name("dec_is_hiconst", eqk(op, 13n))
  +is_trap = H.name("dec_is_trap", eqk(op, 15n))
  +rf_we = H.name("rf_we", H.any_of([is_arith, is_jsr, is_jsrr, is_logic, is_ldr, is_const, is_shift, is_hiconst, is_trap]))
  Dec{H.name("rs_sel", H.mux(H.or(is_compare, is_hiconst), H.bits(9n, 3n, i), H.mux(is_rti, H.k(3n, 7n), H.bits(6n, 3n, i)))),
      H.name("rt_sel", H.mux(is_str, H.bits(9n, 3n, i), H.bits(0n, 3n, i))),
      H.name("wsel", H.mux(H.any_of([is_jsr, is_jsrr, is_trap]), H.k(3n, 7n), H.bits(9n, 3n, i))),
      rf_we,
      H.name("nzp_we", H.or(rf_we, is_compare)),
      H.name("dec_select_pc_plus_one", H.any_of([is_trap, is_jsrr, is_jsr])),
      is_ldr,
      is_str,
      is_branch,
      H.name("dec_is_control_insn", H.any_of([is_jsr, is_jsrr, is_rti, is_jmpr, is_jmp, is_trap]))}

# lc4_single.v
# ------------

def datapath.go(+pc: H.W, +nzp: H.W, +rf: H.Mem, +i: H.W, +ld: H.W, d: Dec) -> P.Out:
  match d:
    case Dec{+r1sel, +r2sel, wsel, rf_we, nzp_we, +pc1_sel, +is_load, +is_store, is_branch, is_control}:
      +pc1 = cla16("pc_adder", pc, k16(0n), H.one())
      +rs = H.name("rs", H.read(rf, r1sel))
      +rt = H.name("rt", H.read(rf, r2sel))
      +res = alu("alu", i, pc, rs, rt)
      +wdata = H.name("wdata", H.cond([(is_load, ld), (pc1_sel, pc1)], res))
      +pass = H.name("nzp_pass", H.any((nzp .&. H.bits(9n, 3n, i) : H.W)))
      P.Out{H.name("next_pc", H.mux(H.or(H.and(is_branch, pass), is_control), res, pc1)),
            rf_we, wsel, wdata, nzp_we,
            H.name("nzp_new", H.cats([H.slt(wdata, k16(0n)), H.eq(wdata, k16(0n)), H.sgt(wdata, k16(0n))])),
            is_store, is_load,
            H.name("dmem_addr", H.mux(H.or(is_load, is_store), res, k16(0n))),
            H.name("dmem_out", H.mux(is_store, rt, k16(0n)))}

# what the instruction i computes, from the PC, the NZP bits, the register
# file and the loaded word
def datapath(c: P.In) -> P.Out:
  match c:
    case P.In{+pc, +nzp, +rf, +i, +ld}:
      datapath.go(pc, nzp, rf, i, ld, decoder(i))

# The processor
# -------------

def rst() -> H.W:
  H.input("rst", 1n)

def gwe() -> H.W:
  H.input("gwe", 1n)

def insn() -> H.W:
  H.input("i_cur_insn", 16n)

def ld() -> H.W:
  H.input("i_cur_dmem_data", 16n)

def sw() -> H.W:
  H.input("switch_data", 8n)

def pc() -> H.W:
  H.reg("pc", 16n)

def nzp() -> H.W:
  H.reg("nzp", 3n)

def rf() -> H.Mem:
  H.mem("rf", 16n, 3n)

def out() -> P.Out:
  datapath(P.In{pc(), nzp(), rf(), insn(), ld()})

def design() -> H.Design:
  H.design("lc4_processor", List.concat(&2, H.Decl, [
    [H.port(rst()), H.port(gwe()), H.port(insn()), H.port(ld()), H.port(sw())],
    P.commit(rst(), gwe(), H.one(), pc(), nzp(), rf(), out()),
    P.outputs(pc(), insn(), ld(), sw(), H.k(2n, 0n), H.one(), out())]))

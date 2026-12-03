# testbeds/lc4/datapath.bend: the LC4 datapath, in the hw DSL: what one
# instruction computes, from the PC, the NZP bits, the register file, the
# instruction and the word loaded from data memory.
#
# The decoder's opcode tests steer the register reads, the units compute in
# parallel, and muxes pick the register write, the NZP write, the memory
# access and the next PC. The single-cycle chip runs it every cycle on the
# instruction the bench drives; a multi-cycle chip would run it on its
# instruction register.
#
# Every intermediate value is named: the Verilog computes it once, under
# the name the CIS 371 labs use where they have one.

import Base
import ../../hdl/hw/hw.bend as H

# What the datapath reads: the PC, the NZP bits, the register file, the
# instruction and the word loaded from data memory
type In is Data:
  In{pc: H.W, nzp: H.W, rf: H.Mem, i: H.W, ld: H.W}

# What one instruction computes
type Out is Data:
  Out{next_pc: H.W, rf_we: H.W, wsel: H.W, wdata: H.W, nzp_we: H.W, nzp_new: H.W, is_str: H.W, is_ldr: H.W, dmem_addr: H.W, dmem_out: H.W}

def k16(+v: Nat) -> H.W:
  H.k(16n, v)

# is the opcode k?
def is_op(x: String, +op: H.W, +k: Nat) -> H.W:
  H.name(x, H.eq(op, H.k(4n, k)))

def datapath(c: In) -> Out:
  match c:
    case In{+pc, +nzp, +rf, +i, +ld}:
      # decode
      +op = H.name("op", H.bits(12n, 4n, i))
      +is_br = is_op("is_br", op, 0n)
      +is_arith = is_op("is_arith", op, 1n)
      +is_cmp = is_op("is_cmp", op, 2n)
      +is_jsr = is_op("is_jsr", op, 4n)
      +is_logic = is_op("is_logic", op, 5n)
      +is_ldr = is_op("is_ldr", op, 6n)
      +is_str = is_op("is_str", op, 7n)
      +is_rti = is_op("is_rti", op, 8n)
      +is_const = is_op("is_const", op, 9n)
      +is_shift = is_op("is_shift", op, 10n)
      +is_jmp = is_op("is_jmp", op, 12n)
      +is_hic = is_op("is_hiconst", op, 13n)
      +is_trap = is_op("is_trap", op, 15n)
      +imm = H.name("imm", H.bit(5n, i))
      +sub1 = H.name("sub1", H.bit(4n, i))
      +sub0 = H.name("sub0", H.bit(3n, i))
      +link = H.name("link", H.or(is_jsr, is_trap))
      # immediates
      +imm5 = H.name("imm5", H.bits(0n, 5n, i))
      +imm6 = H.name("imm6", H.bits(0n, 6n, i))
      +imm7 = H.name("imm7", H.bits(0n, 7n, i))
      +imm9 = H.name("imm9", H.bits(0n, 9n, i))
      +imm11 = H.name("imm11", H.bits(0n, 11n, i))
      +sx5 = H.sext(11n, imm5)
      # register reads: CMP and HICONST read insn[11:9], RTI reads R7
      +rs_sel = H.name("rs_sel", H.mux(H.or(is_cmp, is_hic), H.bits(9n, 3n, i), H.mux(is_rti, H.k(3n, 7n), H.bits(6n, 3n, i))))
      +rt_sel = H.name("rt_sel", H.mux(is_str, H.bits(9n, 3n, i), H.bits(0n, 3n, i)))
      +rs = H.name("rs", H.read(rf, rs_sel))
      +rt = H.name("rt", H.read(rf, rt_sel))
      +pc1 = H.name("pc1", (pc + k16(1n) : H.W))
      # the units
      +arith = H.name("arith", H.mux(imm, (rs + sx5 : H.W), H.mux(sub1, H.mux(sub0, (rs / rt : H.W), (rs - rt : H.W)), H.mux(sub0, (rs * rt : H.W), (rs + rt : H.W)))))
      +logic = H.name("logic_r", H.mux(imm, (rs .&. sx5 : H.W), H.mux(sub1, H.mux(sub0, (rs .^. rt : H.W), (rs .|. rt : H.W)), H.mux(sub0, H.not(rs), (rs .&. rt : H.W)))))
      +amt = H.name("amt", H.bits(0n, 4n, i))
      +shift = H.name("shift", H.mux(imm, H.mux(sub1, (rs % rt : H.W), H.shr(rs, amt)), H.mux(sub1, H.sshr(rs, amt), H.shl(rs, amt))))
      +hiconst = H.name("hiconst", H.cat(H.bits(0n, 8n, i), H.bits(0n, 8n, rs)))
      +alu = H.name("alu", H.cond([(is_arith, arith), (is_logic, logic), (is_shift, shift), (is_hic, hiconst)], H.sext(7n, imm9)))
      +addr = H.name("addr", (rs + H.sext(10n, imm6) : H.W))
      # register write
      +rf_we = H.name("rf_we", H.any_of([is_arith, is_logic, is_shift, is_const, is_hic, is_ldr, link]))
      +wsel = H.name("wsel", H.mux(link, H.k(3n, 7n), H.bits(9n, 3n, i)))
      +wdata = H.name("wdata", H.cond([(is_ldr, ld), (link, pc1)], alu))
      # NZP: N is the sign, Z is zero, P is neither; compares: <, ==, >
      +cmp_b = H.name("cmp_b", H.mux(H.bit(8n, i), H.mux(H.bit(7n, i), H.zext(9n, imm7), H.sext(9n, imm7)), rt))
      +cmp_nzp = H.name("cmp_nzp", H.mux(H.bit(7n, i), H.cats([H.lt(rs, cmp_b), H.eq(rs, cmp_b), H.gt(rs, cmp_b)]), H.cats([H.slt(rs, cmp_b), H.eq(rs, cmp_b), H.sgt(rs, cmp_b)])))
      +neg = H.name("neg", H.bit(15n, wdata))
      +zero = H.name("zero", H.eq(wdata, k16(0n)))
      +nzp_we = H.name("nzp_we", H.or(rf_we, is_cmp))
      +nzp_new = H.name("nzp_new", H.mux(is_cmp, cmp_nzp, H.cats([neg, zero, H.not(H.or(neg, zero))])))
      # the next PC
      +taken = H.name("taken", H.any((nzp .&. H.bits(9n, 3n, i) : H.W)))
      +br_pc = H.name("br_pc", H.mux(taken, (pc1 + H.sext(7n, imm9) : H.W), pc1))
      +jsr_pc = H.name("jsr_pc", H.mux(H.bit(11n, i), H.cats([H.bit(15n, pc), imm11, H.k(4n, 0n)]), rs))
      +jmp_pc = H.name("jmp_pc", H.mux(H.bit(11n, i), (pc1 + H.sext(5n, imm11) : H.W), rs))
      +trap_pc = H.name("trap_pc", H.cat(H.k(8n, 128n), H.bits(0n, 8n, i)))
      +next_pc = H.name("next_pc", H.cond([(is_br, br_pc), (is_jsr, jsr_pc), (is_jmp, jmp_pc), (is_rti, rs), (is_trap, trap_pc)], pc1))
      # data memory
      +mem = H.name("mem", H.or(is_ldr, is_str))
      +dmem_addr = H.name("dmem_addr", H.mux(mem, addr, k16(0n)))
      +dmem_out = H.name("dmem_out", H.mux(is_str, rt, k16(0n)))
      Out{next_pc, rf_we, wsel, wdata, nzp_we, nzp_new, is_str, is_ldr, dmem_addr, dmem_out}

# The lab's outputs
# -----------------

# the lc4_processor outputs of the CIS 371 labs, for the instruction i at the
# PC pc retiring with writes o; stall: the test_stall code; go: the cycle
# executes (else the data memory is not written)
def outputs(+pc: H.W, +i: H.W, +ld: H.W, sw: H.W, stall: H.W, go: H.W, o: Out) -> List<&2, H.Decl>:
  match o:
    case Out{_, rf_we, wsel, wdata, nzp_we, nzp_new, is_str, is_ldr, +dmem_addr, +dmem_out}:
      +dmem_we = H.name("dmem_we", H.and(go, is_str))
      [H.out("o_cur_pc", pc),
       H.out("o_dmem_addr", dmem_addr),
       H.out("o_dmem_we", dmem_we),
       H.out("o_dmem_towrite", dmem_out),
       H.out("test_stall", stall),
       H.out("test_cur_pc", pc),
       H.out("test_cur_insn", i),
       H.out("test_regfile_we", rf_we),
       H.out("test_regfile_wsel", wsel),
       H.out("test_regfile_data", wdata),
       H.out("test_nzp_we", nzp_we),
       H.out("test_nzp_new_bits", nzp_new),
       H.out("test_dmem_we", dmem_we),
       H.out("test_dmem_addr", dmem_addr),
       H.out("test_dmem_data", H.mux(is_ldr, ld, dmem_out)),
       H.out("led_data", sw)]

# The writes
# ----------

# at the rising edge, when gwe is high: on rst, the PC to 0x8200 and the
# NZP bits to 0 (the register file keeps its words); else, when go is high
# (the cycle executes), the writes of o: the next PC, the NZP bits if
# nzp_we, the register file if rf_we
def commit(+rst: H.W, +gwe: H.W, go: H.W, +pc: H.W, +nzp: H.W, rf: H.Mem, o: Out) -> List<&2, H.Decl>:
  match o:
    case Out{next_pc, rf_we, wsel, wdata, nzp_we, nzp_new, _, _, _, _}:
      +run = H.name("commit", H.all_of([gwe, H.not(rst), go]))
      [H.next(pc, 33280n, H.cond([(H.and(gwe, rst), k16(33280n)), (run, next_pc)], pc)),
       H.next(nzp, 0n, H.cond([(H.and(gwe, rst), H.k(3n, 0n)), (H.and(run, nzp_we), nzp_new)], nzp)),
       H.write(rf, H.and(run, rf_we), wsel, wdata)]

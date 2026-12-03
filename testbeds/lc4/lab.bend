# testbeds/lc4/lab.bend: LC4 behind the CIS 371 lab's processor interface,
# as a spec machine (hdl/spec/implements.bend).
#
# The lab's processor keeps its memory outside: each cycle the bench drives
# the instruction at the PC the processor shows (i_cur_insn) and the word at
# the data address it shows (i_cur_dmem_data), and holds rst and gwe (the
# processor changes state only in cycles with gwe high). The spec's state is
# an LC4 machine (isa/spec.bend), memory included. In a cycle it is shown
# (gwe high):
# - with rst high, the machine resets: PC 0x8200, NZP 000, the registers
#   and memory as they were
# - else, if the bench's instruction is not the word at the PC, or the bench
#   loads a word that is not the word at the address, the spec stops: it
#   claims nothing about a bench that does not behave as the machine's
#   memory. Likewise at an instruction that does not decode.
# - else the machine executes the instruction (isa/spec.bend's exec and
#   apply), and the processor must show what the lab testbench checks: the
#   PC, the instruction, and its writes (Retire)
#
# step_faithful (LAWS.bend) shows that with a bench that answers as memory,
# the spec steps exactly as isa/spec.bend's step.

import Base
import ../../hdl/bits.bend as W
import ../../hdl/mem.bend as M
import ../../hdl/core/bits.bend as B
import ../../hdl/core/sem.bend as S
import ../../hdl/sim/logic.bend as G
import ../../hdl/sim/expr.bend as E
import ../../hdl/spec/implements.bend as Spec
import ./isa/spec.bend as L

# What the processor shows
# ------------------------

# what the lab testbench checks in a cycle: the PC, the instruction, and its
# writes; the register written and its value only when it writes one, the
# NZP bits only when it sets them
type Obs is Data:
  Reset{}
  Fetch{}
  Retired{pc: G.Vec, insn: G.Vec, rf_we: G.Vec, wsel: G.Vec, wdata: G.Vec, nzp_we: G.Vec, nzp: G.Vec, dmem_we: G.Vec, dmem_addr: G.Vec, dmem_data: G.Vec}

def mask.go(b: G.L, +v: G.Vec) -> G.Vec:
  match b:
    case G.L1{}:
      v
    case _:
      G.fill(G.width(v), G.L0{})

# v when we is 1, else zeros: a field the testbench checks only when its
# enable is set
def mask(+we: G.Vec, +v: G.Vec) -> G.Vec:
  mask.go(G.hd(we), v)

# what a processor shows, read from its signals
def retired(+e: E.Env) -> Obs:
  +we = E.get(e, "test_regfile_we")
  +nwe = E.get(e, "test_nzp_we")
  Retired{E.get(e, "test_cur_pc"), E.get(e, "test_cur_insn"), we, mask(we, E.get(e, "test_regfile_wsel")), mask(we, E.get(e, "test_regfile_data")), nwe, mask(nwe, E.get(e, "test_nzp_new_bits")), E.get(e, "test_dmem_we"), E.get(e, "test_dmem_addr"), E.get(e, "test_dmem_data")}

def view.ok(stall0: Bool, +e: E.Env) -> Maybe<&2, Obs>:
  match stall0:
    case True{}:
      Some{retired(e)}
    case False{}:
      None{}

def view.go(gwe: G.L, rst: G.L, stall0: Bool, +e: E.Env) -> Maybe<&2, Obs>:
  match gwe rst:
    case G.L1{} G.L1{}:
      Some{Reset{}}
    case G.L1{} G.L0{}:
      view.ok(stall0, e)
    case _ _:
      None{}

# a cycle shows something when gwe is high: a reset (rst high), or, when it
# is not a stall cycle (test_stall 0), what it retires
def view(+e: E.Env) -> Maybe<&2, Obs>:
  view.go(G.hd(E.get(e, "gwe")), G.hd(E.get(e, "rst")), G.same(E.get(e, "test_stall"), G.of_nat(2n, 0n)), e)

# What the spec says it shows
# ---------------------------

def vec(n: Nat, w: Word(n)) -> G.Vec:
  G.of_word(n, w)

def flag(b: Bool) -> G.Vec:
  G.bit(G.of_bool(b))

# what the testbench sees an instruction insn at pc retire with writes r
def record(+pc: Word(16n), +insn: Word(16n), r: L.Retire) -> Obs:
  match r:
    case L.Retire{+rf_we, rd, rd_val, +nzp_we, nzp, mem_we, mem_addr, mem_val, _, _}:
      Retired{vec(16n, pc), vec(16n, insn), flag(rf_we), mask(flag(rf_we), vec(3n, rd)), mask(flag(rf_we), vec(16n, rd_val)), flag(nzp_we), mask(flag(nzp_we), vec(3n, nzp)), flag(mem_we), vec(16n, mem_addr), vec(16n, mem_val)}

# The spec
# --------

# A cycle's inputs
# ----------------

# what the bench drives in a cycle: rst, gwe, the instruction, the data
# memory's word, and the switches
type In is Data:
  In{rst: Bool, gwe: Bool, insn: Word(16n), ld: Word(16n), sw: Word(8n)}

# the bench's input values, by port
def to_env(+x: In) -> S.Env:
  match x:
    case In{rst, gwe, insn, ld, sw}:
      S.ECon{"rst", B.bit(rst), S.ECon{"gwe", B.bit(gwe), S.ECon{"i_cur_insn", B.BV{16n, insn}, S.ECon{"i_cur_dmem_data", B.BV{16n, ld}, S.ECon{"switch_data", B.BV{8n, sw}, S.ENil{}}}}}}

def Machine.pc(m: L.Machine) -> Word(16n):
  match m:
    case L.Machine{pc, _, _, _, _}:
      pc

def Machine.regs(m: L.Machine) -> M.Mem<16n>:
  match m:
    case L.Machine{_, _, _, regs, _}:
      regs

def Machine.mem(m: L.Machine) -> M.Mem<16n>:
  match m:
    case L.Machine{_, _, _, _, mem}:
      mem

# the machine after a reset
def reset(m: L.Machine) -> L.Machine:
  match m:
    case L.Machine{_, _, _, regs, mem}:
      L.Machine{W.of_nat(16n, 33280n), W.of_nat(3n, 0n), False{}, regs, mem}

# the machine at power-up, with memory mem: as after a reset, its registers 0
def boot(mem: M.Mem<16n>) -> L.Machine:
  L.Machine{W.of_nat(16n, 33280n), W.of_nat(3n, 0n), False{}, M.MemZ{}, mem}

# the writes of instruction ins at m, which loads ld (from the bench)
def exec(+ins: L.Insn, m: L.Machine, +ld: Word(16n)) -> L.Retire:
  match m:
    case L.Machine{+pc, nzp, priv, regs, _}:
      L.exec.go(ins, pc, W.add(16n, pc, W.of_nat(16n, 1n)), nzp, priv, regs, ld)

def step.exec(+r: L.Retire, +m: L.Machine, +insn: Word(16n)) -> Spec.Step<L.Machine, Obs>:
  Spec.Go{L.apply(m, r), record(Machine.pc(m), insn, r)}

def step.load(ok: Bool, +ins: L.Insn, +m: L.Machine, +insn: Word(16n), +ld: Word(16n)) -> Spec.Step<L.Machine, Obs>:
  match ok:
    case True{}:
      step.exec(exec(ins, m, ld), m, insn)
    case False{}:
      Spec.Stop{}

# the bench's load data is the word at the address ins loads from (or ins
# loads nothing)
def load_ok(+ins: L.Insn, +m: L.Machine, +ld: Word(16n)) -> Bool:
  match ins:
    case L.LDR{_, _, _}:
      W.eq(16n, ld, M.get(16n, 16n, L.loads(ins, Machine.regs(m)), Machine.mem(m)))
    case _:
      True{}

def step.decode(mi: Maybe<&2, L.Insn>, +m: L.Machine, +insn: Word(16n), +ld: Word(16n)) -> Spec.Step<L.Machine, Obs>:
  match mi:
    case Some{+ins}:
      step.load(load_ok(ins, m, ld), ins, m, insn, ld)
    case None{}:
      Spec.Stop{}

def step.fetch(ok: Bool, +m: L.Machine, +insn: Word(16n), +ld: Word(16n)) -> Spec.Step<L.Machine, Obs>:
  match ok:
    case True{}:
      step.decode(L.decode(insn), m, insn, ld)
    case False{}:
      Spec.Stop{}

def step.rst(r: Bool, +m: L.Machine, +insn: Word(16n), +ld: Word(16n)) -> Spec.Step<L.Machine, Obs>:
  match r:
    case True{}:
      Spec.Go{reset(m), Reset{}}
    case False{}:
      step.fetch(W.eq(16n, insn, M.get(16n, 16n, Machine.pc(m), Machine.mem(m))), m, insn, ld)

# one shown cycle, with the bench's inputs x
def step(+m: L.Machine, +x: In) -> Spec.Step<L.Machine, Obs>:
  match x:
    case In{rst, _, insn, ld, _}:
      step.rst(rst, m, insn, ld)

# A processor that fetches
# ------------------------
#
# A processor that spends a cycle fetching each instruction (a FETCH cycle,
# test_stall 2) before the cycle that executes it. The lab testbench checks
# nothing in a FETCH cycle, but the processor reads the instruction then:
# the spec sees FETCH cycles (Fetch), and stops if the bench's instruction
# is not the word at the PC. The cycle after a FETCH executes the word at
# the PC, whatever the bench drives as the instruction then.

# the machine, and whether its next instruction has been fetched
type MState is Data:
  MState{m: L.Machine, fetched: Bool}

def mview.stall(st0: Bool, st2: Bool, +e: E.Env) -> Maybe<&2, Obs>:
  match st0 st2:
    case True{} _:
      Some{retired(e)}
    case False{} True{}:
      Some{Fetch{}}
    case False{} False{}:
      None{}

def mview.go(gwe: G.L, rst: G.L, +e: E.Env) -> Maybe<&2, Obs>:
  match gwe rst:
    case G.L1{} G.L1{}:
      Some{Reset{}}
    case G.L1{} G.L0{}:
      mview.stall(G.same(E.get(e, "test_stall"), G.of_nat(2n, 0n)), G.same(E.get(e, "test_stall"), G.of_nat(2n, 2n)), e)
    case _ _:
      None{}

# a cycle shows something when gwe is high: a reset (rst high), a FETCH
# (test_stall 2), or what it retires (test_stall 0)
def mview(+e: E.Env) -> Maybe<&2, Obs>:
  mview.go(G.hd(E.get(e, "gwe")), G.hd(E.get(e, "rst")), e)

def mstep.lift(r: Spec.Step<L.Machine, Obs>) -> Spec.Step<MState, Obs>:
  match r:
    case Spec.Go{n, o}:
      Spec.Go{MState{n, False{}}, o}
    case Spec.Stop{}:
      Spec.Stop{}

# the cycle executing the instruction word w, fetched from the PC
def mstep.exec(+w: Word(16n), +m: L.Machine, +ld: Word(16n)) -> Spec.Step<MState, Obs>:
  mstep.lift(step.decode(L.decode(w), m, w, ld))

def mstep.fetch(ok: Bool, m: L.Machine) -> Spec.Step<MState, Obs>:
  match ok:
    case True{}:
      Spec.Go{MState{m, True{}}, Fetch{}}
    case False{}:
      Spec.Stop{}

def mstep.phase(f: Bool, +m: L.Machine, +insn: Word(16n), +ld: Word(16n)) -> Spec.Step<MState, Obs>:
  match f:
    case False{}:
      mstep.fetch(W.eq(16n, insn, M.get(16n, 16n, Machine.pc(m), Machine.mem(m))), m)
    case True{}:
      mstep.exec(M.get(16n, 16n, Machine.pc(m), Machine.mem(m)), m, ld)

def mstep.rst(r: Bool, f: Bool, +m: L.Machine, +insn: Word(16n), +ld: Word(16n)) -> Spec.Step<MState, Obs>:
  match r:
    case True{}:
      Spec.Go{MState{reset(m), False{}}, Reset{}}
    case False{}:
      mstep.phase(f, m, insn, ld)

# one shown cycle, with the bench's inputs x
def mstep(+s: MState, +x: In) -> Spec.Step<MState, Obs>:
  match s x:
    case MState{m, f} In{rst, _, insn, ld, _}:
      mstep.rst(rst, f, m, insn, ld)

# at power-up, with memory mem: nothing fetched yet
def mboot(mem: M.Mem<16n>) -> MState:
  MState{boot(mem), False{}}

# tools/simcheck.bend: runs designs three ways, the hw semantics
# (hdl/hw/sem.bend), the core semantics of the lowered design (Sem), and
# the compiled Verilog in the IEEE simulator (Sim), on pseudo-random inputs
# under several schedules, and reports whether the inputs, registers and
# outputs agree in every cycle. A test of what hdl/OPEN.bend's
# lower_correct, compile_correct and hw_compiled claim.
#
#   bend tools/simcheck.bend -o build/simcheck && build/simcheck

import Base
import ../hdl/core/bits.bend as B
import ../hdl/core/sem.bend as S
import ../hdl/hw/hw.bend as H
import ../hdl/hw/sem.bend as HS
import ../hdl/hw/check.bend as HC
import ../hdl/core/ir.bend as I
import ../hdl/core/check.bend as C
import ../hdl/compile/compile.bend as Co
import ../hdl/sim/logic.bend as G
import ../hdl/sim/expr.bend as E
import ../hdl/sim/sim.bend as Sim
import ./designs.bend as Ds

# Conversions
# -----------

def to4(env: S.Env) -> E.Env:
  match env:
    case S.ENil{}:
      E.ENil{}
    case S.ECon{x, v, rest}:
      E.ECon{x, G.of_bits(v), to4(rest)}
    case S.EMem{_, _, _, _, rest}:
      to4(rest)

def to4s(es: List<&2, S.Env>) -> List<&2, E.Env>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, t}:
      to4(e) <> to4s(t)

def show_bit(b: G.L) -> String:
  match b:
    case G.L0{}:
      "0"
    case G.L1{}:
      "1"
    case G.LX{}:
      "x"
    case G.LZ{}:
      "z"

def show_vec(v: G.Vec) -> String:
  match v:
    case G.VNil{}:
      ""
    case G.VCon{h, t}:
      show_vec(t) ++ show_bit(h)

def show_env(env: E.Env) -> String:
  match env:
    case E.ENil{}:
      ""
    case E.ECon{x, v, rest}:
      x ++ "=" ++ show_vec(v) ++ " " ++ show_env(rest)
    case E.EArr{_, _, rest}:
      show_env(rest)

def same_env(a: E.Env, b: E.Env) -> Bool:
  match a b:
    case E.ENil{} E.ENil{}:
      True{}
    case E.ECon{x, v, r1} E.ECon{y, w, r2}:
      Bool.and(Bool.and(String.eq(x, y), G.same(v, w)), same_env(r1, r2))
    case _ _:
      False{}

def same_trace(a: List<&2, E.Env>, b: List<&2, E.Env>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, t1} Con{y, t2}:
      Bool.and(same_env(x, y), same_trace(t1, t2))
    case _ _:
      False{}

# Inputs
# ------

def lcg(x: Nat) -> Nat:
  Nat.mod(Nat.add(Nat.mul(x, 75n), 74n), 65537n)

# inputs for one cycle: each input port a pseudo-random value from seed
def inputs.go(ds: List<&2, H.Decl>, +seed: Nat) -> S.Env:
  match ds:
    case Nil{}:
      S.ENil{}
    case Con{H.DIn{x, +w}, t}:
      S.ECon{x, B.of_nat(w, Nat.div(lcg(seed), 16n)), inputs.go(t, lcg(seed))}
    case Con{_, t}:
      inputs.go(t, seed)

def inputs(n: Nat, +ss: List<&2, H.Decl>, +seed: Nat) -> List<&2, S.Env>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      inputs.go(ss, seed) <> inputs(p, ss, lcg(Nat.add(seed, 7n)))

def schedule(n: Nat, +seed: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Nat.div(lcg(seed), 64n) <> schedule(p, lcg(seed))

def show_first(es: List<&2, E.Env>) -> String:
  match es:
    case Nil{}:
      "(none)"
    case Con{e, _}:
      show_env(e)

def first_diff.if(same: Bool, +k: Nat, a: E.Env, b: E.Env, rest: String) -> String:
  match same:
    case True{}:
      rest
    case False{}:
      "cycle " ++ Nat.show(k) ++ "\n    got:  " ++ show_env(a) ++ "\n    want: " ++ show_env(b)

# the first cycle where got and want differ
def first_diff(got: List<&2, E.Env>, want: List<&2, E.Env>, +k: Nat) -> String:
  match got want:
    case Con{+a, t1} Con{+b, t2}:
      first_diff.if(same_env(a, b), k, a, b, first_diff(t1, t2, 1n+k))
    case _ _:
      "lengths differ at cycle " ++ Nat.show(k)

def verdict.go(ok: Bool, got: List<&2, E.Env>, want: List<&2, E.Env>) -> String:
  match ok:
    case True{}:
      "agree"
    case False{}:
      "DIFFER at " ++ first_diff(got, want, 0n)

# Checking
# --------

def verdict(r: Sim.Run<List<&2, E.Env>>, +want: List<&2, E.Env>) -> String:
  match r:
    case Sim.Ran{+got}:
      verdict.go(same_trace(got, want), got, want)
    case Sim.OutOfFuel{}:
      "out of fuel"
    case Sim.Unsupported{w}:
      "unsupported: " ++ w

def check(+d: H.Design, +cycles: Nat, +seed: Nat, +sch: List<&2, Nat>) -> String:
  +ins = inputs(cycles, H.Design.decls(d), seed)
  verdict(Sim.trace(100000n, sch, Co.module(H.lower_design(d)), "clk", H.observed(d), to4s(ins)), to4s(HS.trace(d, ins)))

# the core semantics of the lowered design against the hw semantics
def lowered(+d: H.Design, +cycles: Nat, +seed: Nat) -> String:
  +ins = inputs(cycles, H.Design.decls(d), seed)
  verdict.go(same_trace(to4s(HS.core_trace(d, ins)), to4s(HS.trace(d, ins))), to4s(HS.core_trace(d, ins)), to4s(HS.trace(d, ins)))

def run(+d: H.Design, n: String) -> IO(Unit):
  do IO<Unit>:
    IO.print(n ++ " ok=" ++ Bool.show(HC.ok(d)))
    IO.print("  lowered (Sem):   " ++ lowered(d, 40n, 5n))
    IO.print("  fifo schedule:   " ++ check(d, 40n, 1n, Nil{}))
    IO.print("  random schedule: " ++ check(d, 40n, 2n, schedule(5000n, 3n)))
    IO.print("  random schedule: " ++ check(d, 40n, 4n, schedule(5000n, 99n)))

# the compiled Verilog in hdl/sim against the core semantics of the lowered
# design: for designs whose hw semantics is too costly to compute (it
# computes a shared wire at each use)
def core_check(+d: H.Design, +cycles: Nat, +seed: Nat, +sch: List<&2, Nat>) -> String:
  +ld = H.lower_design(d)
  +ins = inputs(cycles, H.Design.decls(d), seed)
  verdict(Sim.trace(100000n, sch, Co.module(ld), "clk", I.signal_names(ld), to4s(ins)), to4s(S.trace(ld, ins)))

def run_core(+d: H.Design, n: String) -> IO(Unit):
  do IO<Unit>:
    IO.print(n ++ " core ok=" ++ Bool.show(C.ok(H.lower_design(d))) ++ " (hw semantics not run)")
    IO.print("  fifo schedule:   " ++ core_check(d, 40n, 1n, Nil{}))
    IO.print("  random schedule: " ++ core_check(d, 40n, 2n, schedule(5000n, 3n)))

def main() -> IO(Unit):
  do IO<Unit>:
    run(Ds.find("counter"), "counter")
    run(Ds.find("alu"), "alu")
    run(Ds.find("regfile"), "regfile")
    run(Ds.find("lc4_single"), "lc4_single")
    run(Ds.find("lc4_multi"), "lc4_multi")
    run_core(Ds.find("lc4_lab3"), "lc4_lab3")

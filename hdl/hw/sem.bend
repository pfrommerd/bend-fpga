# hdl/hw/sem.bend: what a hw design means, cycle by cycle. This is what
# design proofs compute.
#
# A wire's value is computed by structural recursion on the wire: eval
# reads the inputs, registers and memories from an environment (the core's
# S.Env, hdl/core/sem.bend) and applies the core's operators
# (hdl/core/bits.bend), so a wire's value computes to the same terms as a
# spec written with the Word operators. A name is the identity, so a
# component's law is an equation over open subwires:
#
#   eval(env, adder(a, b)) == B.add(eval(env, a), eval(env, b))
#
# holds for every a and b, and rewrites inside any design that uses it.
#
# A cycle: the inputs are sampled at their widths (now), the outputs are
# computed from them and the registers (shown: the inputs, registers and
# outputs, the names observed), and at the rising edge every register
# takes its next value and every memory its write (next). The state
# between cycles is an S.Env of the registers (in the order declared), then
# the memories: boot gives it at power-up.
#
# lower_correct (hdl/OPEN.bend) claims the core semantics of the lowered
# design (hdl/hw/hw.bend's lower_design) shows the same; tools/simcheck.bend
# tests it.

import Base
import ../core/bits.bend as B
import ../core/ir.bend as I
import ../core/sem.bend as S
import ../mem.bend as M
import ./hw.bend as H

# Wires
# -----

# the value of e, reading inputs, registers and memories from env
def eval(+env: S.Env, e: H.W) -> B.Bits:
  match e:
    case H.Lit{n, v}:
      B.of_nat(n, v)
    case H.In{x, _}:
      S.get(env, x)
    case H.Reg{x, _}:
      S.get(env, x)
    case H.Un{op, a}:
      S.eval1(op, eval(env, a))
    case H.Bin{op, a, b}:
      S.eval2(op, eval(env, a), eval(env, b))
    case H.Mux{c, a, b}:
      B.pick(B.truth(eval(env, c)), eval(env, a), eval(env, b))
    case H.Cat{lo, hi}:
      B.cat(eval(env, lo), eval(env, hi))
    case H.Slice{lo, len, a}:
      B.slice(lo, len, eval(env, a))
    case H.Zext{k, a}:
      B.zext(k, eval(env, a))
    case H.Sext{k, a}:
      B.sext(k, eval(env, a))
    case H.MRead{m, _, a}:
      S.mread(env, m, eval(env, a))
    case H.Name{_, a}:
      eval(env, a)

# Cycles
# ------

def inputs(ds: List<&2, H.Decl>, +ins: S.Env, base: S.Env) -> S.Env:
  match ds:
    case Nil{}:
      base
    case Con{H.DIn{+x, n}, t}:
      S.ECon{x, B.sample(n, S.get(ins, x)), inputs(t, ins, base)}
    case Con{_, t}:
      inputs(t, ins, base)

# the values a cycle reads: each input port the value the bench drives
# (ins), read at its width, then the registers and memories (regs)
def now(d: H.Design, +regs: S.Env, +ins: S.Env) -> S.Env:
  inputs(H.Design.decls(d), ins, regs)

def outs(ds: List<&2, H.Decl>, +env: S.Env, base: S.Env) -> S.Env:
  match ds:
    case Nil{}:
      base
    case Con{H.DOut{x, v}, t}:
      S.ECon{x, eval(env, v), outs(t, env, base)}
    case Con{_, t}:
      outs(t, env, base)

# what a cycle shows: the observed signals (inputs, registers, outputs)
def shown(+d: H.Design, +env: S.Env) -> S.Env:
  S.project(H.observed(d), outs(H.Design.decls(d), env, env))

def writes(ds: List<&2, H.Decl>, +env: S.Env, +w: S.Env) -> S.Env:
  match ds:
    case Nil{}:
      w
    case Con{H.DReg{x, _, _, v}, t}:
      writes(t, env, S.ECon{x, eval(env, v), w})
    case Con{H.DMem{x, _, _, we, a, dd}, t}:
      writes(t, env, S.pick_env(B.truth(eval(env, we)), S.mset(w, x, eval(env, a), eval(env, dd)), w))
    case Con{_, t}:
      writes(t, env, w)

def reg_names(ds: List<&2, H.Decl>) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{H.DReg{x, _, _, _}, t}:
      x <> reg_names(t)
    case Con{_, t}:
      reg_names(t)

def mem_names(ds: List<&2, H.Decl>) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{H.DMem{x, _, _, _, _, _}, t}:
      x <> mem_names(t)
    case Con{_, t}:
      mem_names(t)

# the registers and memories at the next rising edge, after a cycle that
# read env, from regs: each register its next value, each memory with its
# write when its enable is set
def next(+d: H.Design, +env: S.Env, +regs: S.Env) -> S.Env:
  +ds = H.Design.decls(d)
  +after = writes(ds, env, regs)
  S.append(S.project(reg_names(ds), after), S.mproject(mem_names(ds), after))

def boot.regs(ds: List<&2, H.Decl>) -> S.Env:
  match ds:
    case Nil{}:
      S.ENil{}
    case Con{H.DReg{x, +n, init, _}, t}:
      S.ECon{x, B.of_nat(n, init), boot.regs(t)}
    case Con{_, t}:
      boot.regs(t)

def boot.mems(ds: List<&2, H.Decl>) -> S.Env:
  match ds:
    case Nil{}:
      S.ENil{}
    case Con{H.DMem{x, w, n, _, _, _}, t}:
      S.EMem{x, w, n, M.MemZ{}, boot.mems(t)}
    case Con{_, t}:
      boot.mems(t)

# the registers and memories at power-up: each register at its init value,
# every word of every memory 0
def boot(d: H.Design) -> S.Env:
  +ds = H.Design.decls(d)
  S.append(boot.regs(ds), boot.mems(ds))

# what each cycle shows, from registers regs, with inputs ins[k] in cycle k
def trace.go(ins: List<&2, S.Env>, +d: H.Design, +regs: S.Env) -> List<&2, S.Env>:
  match ins:
    case Nil{}:
      Nil{}
    case Con{+i, rest}:
      +env = now(d, regs, i)
      shown(d, env) <> trace.go(rest, d, next(d, env, regs))

# what each cycle shows from power-up, with inputs ins[k] in cycle k
def trace(+d: H.Design, ins: List<&2, S.Env>) -> List<&2, S.Env>:
  trace.go(ins, d, boot(d))

# the core semantics' trace (hdl/core/sem.bend) of the lowered design,
# restricted to the signals observed: what lower_correct equates with trace
def core_trace.go(+xs: List<&2, String>, es: List<&2, S.Env>) -> List<&2, S.Env>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, t}:
      S.project(xs, e) <> core_trace.go(xs, t)

def core_trace(+d: H.Design, ins: List<&2, S.Env>) -> List<&2, S.Env>:
  core_trace.go(H.observed(d), S.trace(H.lower_design(d), ins))

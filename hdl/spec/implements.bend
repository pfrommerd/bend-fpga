# hdl/spec/implements.bend: the words a design's laws are written in.
#
# A spec is a machine: from a state, the inputs of a cycle either step it to
# a new state and an output, or stop it (the spec says nothing past there).
# A design implements a spec when, simulated as Verilog by the IEEE 1364
# simulator (hdl/sim), every output it shows is the spec's:
#
#   Implements(~to_env, ~step, ~view, init, module, observed)
#
# holds when, for every sequence of inputs a bench can drive (two-state
# values, one set per clock cycle: a cycle's inputs are a record, In, which
# to_env gives each input port its value from), every order of events the
# standard allows (a schedule), and any fuel:
# - a run that finishes shows, in each cycle k, through view, either
#   nothing (None: the design produced no output this cycle) or an output,
#   and the outputs it shows are those of the spec started at init, fed
#   with the inputs of the cycles that showed one
# - a run that runs out of fuel says nothing
# - a module the simulator refuses makes the claim false
#
# view reads the values of the signals named observed, as the simulator
# shows them once the cycle's inputs have settled: four-state values, so an
# x or z where the spec has a 0 or 1 is a mismatch.

import Base
import ../core/bits.bend as B
import ../core/ir.bend as I
import ../core/sem.bend as S
import ../compile/compile.bend as Co
import ../verilog/ast.bend as A
import ../sim/logic.bend as G
import ../sim/expr.bend as E
import ../sim/sim.bend as Sim
import ../hw/hw.bend as H
import ../hw/sem.bend as HS

# Specs
# -----

# one step of a spec: stopped, or a next state and an output
type Step<-St: Data, -O: Data> is Data:
  Stop{}
  Go{next: St, out: O}

# Simulator runs
# --------------

# what a simulator run claims: a finished run's observations satisfy P; a
# run out of fuel claims nothing; a refused module claims what is false
def Observed(r: Sim.Run<List<&2, E.Env>>, P: List<&2, E.Env> -> Type) -> Type:
  match r:
    case Sim.Ran{obs}:
      P(obs)
    case Sim.OutOfFuel{}:
      Unit
    case Sim.Unsupported{_}:
      Empty

def bench.env(i: S.Env) -> E.Env:
  match i:
    case S.ENil{}:
      E.ENil{}
    case S.ECon{x, v, rest}:
      E.ECon{x, G.of_bits(v), bench.env(rest)}
    case S.EMem{_, _, _, _, rest}:
      bench.env(rest)

# the inputs a bench drives, as the simulator takes them
def bench(ins: List<&2, S.Env>) -> List<&2, E.Env>:
  match ins:
    case Nil{}:
      Nil{}
    case Con{i, t}:
      bench.env(i) <> bench(t)

def after.go(~St: Data, ~O: Data, r: Step<St, O>) -> Maybe<&2, St>:
  match r:
    case Stop{}:
      None{}
    case Go{n, _}:
      Some{n}

# Agreeing with a spec
# --------------------

# the spec's state after a cycle with inputs i that showed o (None: the
# spec has stopped)
def after(~St: Data, ~I: Data, ~O: Data, ~step: @+s: St -> @+i: I -> Step<St, O>, s: Maybe<&2, St>, +i: I, o: Maybe<&2, O>) -> Maybe<&2, St>:
  match s o:
    case Some{st} Some{_}:
      after.go(~St, ~O, step(st, i))
    case Some{st} None{}:
      Some{st}
    case None{} _:
      None{}

def Agrees.step(~St: Data, ~O: Data, r: Step<St, O>, x: O) -> Type:
  match r:
    case Stop{}:
      Unit
    case Go{_, y}:
      {x == y : O}

# a cycle with inputs i showing o agrees with the spec at s: it shows
# nothing, or the spec has stopped, or o is the spec's output
def Agrees.cycle(~St: Data, ~I: Data, ~O: Data, ~step: @+s: St -> @+i: I -> Step<St, O>, s: Maybe<&2, St>, +i: I, o: Maybe<&2, O>) -> Type:
  match s o:
    case Some{st} Some{x}:
      Agrees.step(~St, ~O, step(st, i), x)
    case _ _:
      Unit

# every cycle agrees with the spec, run from s on the inputs of the cycles
# that showed an output
def Agrees(~St: Data, ~I: Data, ~O: Data, ~step: @+s: St -> @+i: I -> Step<St, O>, ins: List<&2, I>, +os: List<&2, Maybe<&2, O>>, +s: Maybe<&2, St>) -> Type:
  match ins os:
    case Con{+i, it} Con{+o, ot}:
      Agrees.cycle(~St, ~I, ~O, ~step, s, i, o) & Agrees(~St, ~I, ~O, ~step, it, ot, after(~St, ~I, ~O, ~step, s, i, o))
    case _ _:
      Unit

def views(~O: Data, ~view: @+e: E.Env -> Maybe<&2, O>, obs: List<&2, E.Env>) -> List<&2, Maybe<&2, O>>:
  match obs:
    case Nil{}:
      Nil{}
    case Con{e, t}:
      view(e) <> views(~O, ~view, t)

# Implementing a spec
# -------------------

# the input values of a bench's cycles, as the simulator takes them
def envs(~In: Data, ~to_env: @+x: In -> S.Env, ins: List<&2, In>) -> List<&2, S.Env>:
  match ins:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      to_env(x) <> envs(~In, ~to_env, t)

# the Verilog module m, clocked by clk, implements the spec step from init:
# for every bench (a cycle's inputs are an In, which to_env names: every
# value of every input port), schedule and fuel, the outputs it shows
# through view (which reads the signals named observed) agree with the spec
# fed the same inputs
def Implements(~St: Data, ~In: Data, ~O: Data, ~to_env: @+x: In -> S.Env, ~step: @+s: St -> @+x: In -> Step<St, O>, ~view: @+e: E.Env -> Maybe<&2, O>, init: St, m: A.Module, observed: List<&2, String>) -> Type:
  @ins: List<&2, In> -> @sch: List<&2, Nat> -> @fuel: Nat ->
    Observed(Sim.trace(fuel, sch, m, "clk", observed, bench(envs(~In, ~to_env, ins))), obs => Agrees(~St, ~In, ~O, ~step, ins, views(~O, ~view, obs), Some{init}))

# Compiling as designed
# ---------------------

# the design d, compiled, runs in the simulator as the DSL semantics says:
# for every bench, schedule and fuel, a run that finishes shows every signal
# of d (its memories aside), in every cycle, at the value hdl/core/sem.bend
# gives it
def Compiled(+d: I.Design) -> Type:
  @ins: List<&2, S.Env> -> @sch: List<&2, Nat> -> @fuel: Nat ->
    Observed(Sim.trace(fuel, sch, Co.module(d), "clk", I.signal_names(d), bench(ins)), obs => {obs == bench(S.trace(d, ins)) : List<&2, E.Env>})

# the hw design d (hdl/hw), lowered and compiled, runs in the simulator as
# the hw semantics (hdl/hw/sem.bend) says: for every bench, schedule and
# fuel, a run that finishes shows the inputs, registers and outputs of d,
# in every cycle, at the values HS.trace gives them
def HwCompiled(+d: H.Design) -> Type:
  @ins: List<&2, S.Env> -> @sch: List<&2, Nat> -> @fuel: Nat ->
    Observed(Sim.trace(fuel, sch, Co.module(H.lower_design(d)), "clk", H.observed(d), bench(ins)), obs => {obs == bench(HS.trace(d, ins)) : List<&2, E.Env>})

# Lemmas
# ------

# a claim about a run carries over to a weaker one
def observed_map(r: Sim.Run<List<&2, E.Env>>, -P: List<&2, E.Env> -> Type, -Q: List<&2, E.Env> -> Type, h: Observed(r, P), f: @obs: List<&2, E.Env> -> P(obs) -> Q(obs)) -> Observed(r, Q):
  match r:
    case Sim.Ran{obs}:
      f(obs, h)
    case Sim.OutOfFuel{}:
      Unit{}
    case Sim.Unsupported{_}:
      h

# nothing disagrees with a spec that has stopped
def agrees_none(~St: Data, ~I: Data, ~O: Data, ~step: @+s: St -> @+i: I -> Step<St, O>, ins: List<&2, I>, os: List<&2, Maybe<&2, O>>) -> Agrees(~St, ~I, ~O, ~step, ins, os, None{}):
  match ins os:
    case Con{i, it} Con{o, ot}:
      (Unit{}, agrees_none(~St, ~I, ~O, ~step, it, ot))
    case Nil{} _:
      Unit{}
    case Con{_, _} Nil{}:
      Unit{}

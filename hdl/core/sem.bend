# hdl/core/sem.bend: what a core design means, cycle by cycle (Amaranth's
# semantics). This is the semantics design proofs reason about; the laws in
# hdl/LAWS.bend carry what holds here over to the compiled Verilog run by the
# IEEE 1364 simulator (hdl/sim), which is what a chip's laws are about.
#
# Amaranth's rules, as this file implements them:
# - statements read signals, not variables: every expression in a block reads
#   the settled values of the cycle, whatever the block assigned before it
# - the last assignment to a signal wins
# - a comb signal no assignment reaches holds its init (reset) value
# - a register no assignment reaches keeps its value
# - comb signals settle: each is what the comb block computes from the
#   others. Check.ok accepts a design only if its comb signals are declared
#   in an order where each depends on earlier ones alone (no comb loops), so
#   settling them one by one, in that order, reaches the one consistent state.

import Base
import ./bits.bend as B
import ./ir.bend as I
import ../mem.bend as M

# Environments
# ------------

# the values of named signals, and the contents of named memories (2^n
# words of w bits); the first binding of a name wins
type Env is Data:
  ENil{}
  ECon{x: String, v: B.Bits, rest: Env}
  EMem{x: String, w: Nat, n: Nat, m: M.Mem<w>, rest: Env}

def get.if(found: Bool, v: B.Bits, rest: B.Bits) -> B.Bits:
  match found:
    case True{}:
      v
    case False{}:
      rest

# the value of x; the empty vector when x is unbound
def get(env: Env, +x: String) -> B.Bits:
  match env:
    case ENil{}:
      B.zeros(0n)
    case ECon{y, v, rest}:
      get.if(I.name_eq(x, y), v, get(rest, x))
    case EMem{_, _, _, _, rest}:
      get(rest, x)

# the word at address a of memory x (memory x being 2^n words of w bits)
def mread(env: Env, +x: String, +a: B.Bits) -> B.Bits:
  match env:
    case ENil{}:
      B.zeros(0n)
    case ECon{_, _, rest}:
      mread(rest, x, a)
    case EMem{y, +w, +n, m, rest}:
      get.if(I.name_eq(x, y), B.BV{w, M.get(w, n, B.word(n, a), m)}, mread(rest, x, a))

def mset.if(found: Bool, y: String, +w: Nat, +n: Nat, +a: B.Bits, +d: B.Bits, m: M.Mem<w>, rest: Env, later: Env) -> Env:
  match found:
    case True{}:
      EMem{y, w, n, M.set(w, n, B.word(n, a), B.word(w, d), m), rest}
    case False{}:
      EMem{y, w, n, m, later}

# env with word a of memory x now d
def mset(env: Env, +x: String, +a: B.Bits, +d: B.Bits) -> Env:
  match env:
    case ENil{}:
      ENil{}
    case ECon{y, v, rest}:
      ECon{y, v, mset(rest, x, a, d)}
    case EMem{+y, w, n, m, +rest}:
      mset.if(I.name_eq(x, y), y, w, n, a, d, m, rest, mset(rest, x, a, d))

def mcopy.if(found: Bool, y: String, w: Nat, n: Nat, m: M.Mem<w>, rest: Env, later: Env) -> Env:
  match found:
    case True{}:
      EMem{y, w, n, m, rest}
    case False{}:
      later

# memory x of env, onto rest
def mcopy(env: Env, +x: String, +rest: Env) -> Env:
  match env:
    case ENil{}:
      rest
    case ECon{_, _, t}:
      mcopy(t, x, rest)
    case EMem{+y, w, n, m, t}:
      mcopy.if(I.name_eq(x, y), y, w, n, m, rest, mcopy(t, x, rest))

# the memories named xs, from env
def mproject(xs: List<&2, String>, +env: Env) -> Env:
  match xs:
    case Nil{}:
      ENil{}
    case Con{+x, t}:
      mcopy(env, x, mproject(t, env))

# the values of xs, in that order
def project(xs: List<&2, String>, +env: Env) -> Env:
  match xs:
    case Nil{}:
      ENil{}
    case Con{+x, t}:
      ECon{x, get(env, x), project(t, env)}

# Expressions
# -----------

def eval1(op: I.Op1, +a: B.Bits) -> B.Bits:
  match op:
    case I.Not{}:
      B.not(a)
    case I.Neg{}:
      B.neg(a)
    case I.Any{}:
      B.bit(B.any(a))
    case I.All{}:
      B.bit(B.all(a))
    case I.Parity{}:
      B.bit(B.parity(a))

def eval2(op: I.Op2, +a: B.Bits, +b: B.Bits) -> B.Bits:
  match op:
    case I.And{}:
      B.and(a, b)
    case I.Or{}:
      B.or(a, b)
    case I.Xor{}:
      B.xor(a, b)
    case I.Add{}:
      B.add(a, b)
    case I.Sub{}:
      B.sub(a, b)
    case I.Mul{}:
      B.mul(a, b)
    case I.Udiv{}:
      B.udiv(a, b)
    case I.Umod{}:
      B.umod(a, b)
    case I.Eq{}:
      B.bit(B.eq(a, b))
    case I.Ne{}:
      B.bit(Bool.not(B.eq(a, b)))
    case I.Ult{}:
      B.bit(B.ult(a, b))
    case I.Ugt{}:
      B.bit(B.ugt(a, b))
    case I.Slt{}:
      B.bit(B.slt(a, b))
    case I.Sgt{}:
      B.bit(B.sgt(a, b))
    case I.Shl{}:
      B.shl(a, b)
    case I.Shr{}:
      B.shr(a, b)
    case I.Sshr{}:
      B.sshr(a, b)

# the value of e, reading signals from r
def eval(+r: Env, e: I.Expr) -> B.Bits:
  match e:
    case I.Lit{v}:
      v
    case I.Read{x}:
      get(r, x)
    case I.Un{op, a}:
      eval1(op, eval(r, a))
    case I.Bin{op, a, b}:
      eval2(op, eval(r, a), eval(r, b))
    case I.Mux{c, a, b}:
      B.pick(B.truth(eval(r, c)), eval(r, a), eval(r, b))
    case I.Cat{lo, hi}:
      B.cat(eval(r, lo), eval(r, hi))
    case I.Slice{x, lo, len}:
      B.slice(lo, len, get(r, x))
    case I.Zext{k, a}:
      B.zext(k, eval(r, a))
    case I.Sext{k, x, _}:
      B.sext(k, get(r, x))
    case I.MRead{m, a}:
      mread(r, m, eval(r, a))

# Statements
# ----------

def pick_env(c: Bool, a: Env, b: Env) -> Env:
  match c:
    case True{}:
      a
    case False{}:
      b

# runs a block: its expressions read r, its assignments overwrite w
def run(s: I.Stmt, +r: Env, +w: Env) -> Env:
  match s:
    case I.Skip{}:
      w
    case I.Assign{x, e}:
      ECon{x, eval(r, e), w}
    case I.If{c, t, e}:
      pick_env(B.truth(eval(r, c)), run(t, r, w), run(e, r, w))
    case I.Seq{a, b}:
      run(b, r, run(a, r, w))
    case I.MWrite{m, a, d}:
      mset(w, m, eval(r, a), eval(r, d))

# Cycles
# ------

def inputs.put(is_in: Bool, +x: String, w: Nat, +ins: Env, rest: Env) -> Env:
  match is_in:
    case True{}:
      ECon{x, B.sample(w, get(ins, x)), rest}
    case False{}:
      rest

# the inputs, each the width it is declared, read bit by bit from ins (0
# where ins has no bit)
def inputs(ss: List<&2, I.Sig>, +ins: Env, base: Env) -> Env:
  match ss:
    case Nil{}:
      base
    case Con{I.Sig{x, w, _, r, _}, t}:
      inputs.put(I.Role.is_input(r), x, w, ins, inputs(t, ins, base))

def comb_inits.put(is_comb: Bool, x: String, v: B.Bits, rest: Env) -> Env:
  match is_comb:
    case True{}:
      ECon{x, v, rest}
    case False{}:
      rest

# each comb signal at its init value
def comb_inits(ss: List<&2, I.Sig>, base: Env) -> Env:
  match ss:
    case Nil{}:
      base
    case Con{I.Sig{x, _, v, r, _}, t}:
      comb_inits.put(I.Role.is_comb(r), x, v, comb_inits(t, base))

def settle.put(is_comb: Bool, +x: String, comb: I.Stmt, +env: Env) -> Env:
  match is_comb:
    case True{}:
      ECon{x, get(run(comb, env, env), x), env}
    case False{}:
      env

# settles the comb signals in declaration order: each becomes what the comb
# block assigns it, reading the signals settled before it
def settle.go(ss: List<&2, I.Sig>, +comb: I.Stmt, env: Env) -> Env:
  match ss:
    case Nil{}:
      env
    case Con{I.Sig{x, _, _, r, _}, t}:
      settle.go(t, comb, settle.put(I.Role.is_comb(r), x, comb, env))

# every signal's value in the cycle: the inputs ins, the registers regs, and
# the comb signals settled from them
def settle(d: I.Design, +regs: Env, +ins: Env) -> Env:
  match d:
    case I.Design{_, +ss, comb, _}:
      settle.go(ss, comb, comb_inits(ss, inputs(ss, ins, regs)))

def append(a: Env, b: Env) -> Env:
  match a:
    case ENil{}:
      b
    case ECon{x, v, rest}:
      ECon{x, v, append(rest, b)}
    case EMem{x, w, n, m, rest}:
      EMem{x, w, n, m, append(rest, b)}

# the registers and memories at the next rising edge: what the sync block
# assigns and writes, reading the settled cycle; a register it does not
# assign keeps its value, a word it does not write too
def next(d: I.Design, +now: Env, +regs: Env) -> Env:
  match d:
    case I.Design{_, +ss, _, sync}:
      +after = run(sync, now, regs)
      append(project(I.names(I.sigs_where(ss, I.Sync{})), after), mproject(I.names(I.memories(ss)), after))

def boot.go(ss: List<&2, I.Sig>) -> Env:
  match ss:
    case Nil{}:
      ENil{}
    case Con{I.Sig{x, _, v, r, _}, t}:
      comb_inits.put(I.Role.is_sync(r), x, v, boot.go(t))

def boot.mem(r: I.Role, x: String, w: Nat, rest: Env) -> Env:
  match r:
    case I.Memory{n}:
      EMem{x, w, n, M.MemZ{}, rest}
    case _:
      rest

def boot.mems(ss: List<&2, I.Sig>) -> Env:
  match ss:
    case Nil{}:
      ENil{}
    case Con{I.Sig{x, w, _, r, _}, t}:
      boot.mem(r, x, w, boot.mems(t))

# the registers and memories at power-up: each register at its init value,
# every word of every memory 0
def boot(d: I.Design) -> Env:
  match d:
    case I.Design{_, +ss, _, _}:
      append(boot.go(ss), boot.mems(I.memories(ss)))

# every signal's value (memories aside) in each cycle, from registers regs, with inputs ins[k]
# in cycle k
def trace.go(ins: List<&2, Env>, +d: I.Design, +regs: Env) -> List<&2, Env>:
  match ins:
    case Nil{}:
      Nil{}
    case Con{+i, rest}:
      +now = settle(d, regs, i)
      project(I.signal_names(d), now) <> trace.go(rest, d, next(d, now, regs))

# every signal's value in each cycle from power-up, with inputs ins[k] in
# cycle k
def trace(+d: I.Design, ins: List<&2, Env>) -> List<&2, Env>:
  trace.go(ins, d, boot(d))

# hdl/sim/expr.bend: the value of a Verilog expression, by the rules of
# IEEE 1364-2005 section 5.
#
# Verilog evaluates an expression in three steps (5.4.1, 5.5.4):
# 1. each operand has a self-determined width and signedness (table 5-22):
#    an identifier its declared width, a sized literal its size, a + b the
#    wider of a and b, a comparison 1 bit, a concatenation the sum, ..
# 2. the width of the context and the expression's type (signed only when
#    every context-determined operand is signed) propagate down to the
#    context-determined operands
# 3. each simple operand (an identifier, literal, select, concatenation,
#    function call, or an operator whose result is self-determined) is
#    computed at its own width, then extended to the propagated width:
#    sign-extended if the propagated type is signed, zero-extended if not
#
# eval(e, w, s) is step 3: e's value at width w under the propagated type s.
# An assignment evaluates its right-hand side at the wider of the two sides,
# under the right-hand side's own type, and truncates it to the left side
# (5.4.1, 6.1.2).

import Base
import ../core/bits.bend as B
import ../verilog/ast.bend as A
import ./logic.bend as G

# Declarations and values
# -----------------------

# a declared net or variable: its name, width, the index of its lowest bit
# ([hi:lo] has lo), whether it is signed, and its depth: 0 for a net or a
# variable, the number of words for an array (reg [w-1:0] x [lo:hi], whose
# lo is then the index of its first word)
type Var is Data:
  Var{name: String, width: Nat, lo: Nat, signed: Bool, depth: Nat}

def Var.name(v: Var) -> String:
  match v:
    case Var{x, _, _, _, _}:
      x

# the words of an array: a binary trie on the word index (its low bit
# first); WZ{} is a subtree whose every word is x
type Words is Data:
  WZ{}
  WL{v: G.Vec}
  WN{lo: Words, hi: Words}

# the values of nets and variables, and the words of arrays
type Env is Data:
  ENil{}
  ECon{x: String, v: G.Vec, rest: Env}
  EArr{x: String, ws: Words, rest: Env}

def get.if(found: Bool, v: G.Vec, rest: G.Vec) -> G.Vec:
  match found:
    case True{}:
      v
    case False{}:
      rest

# the value of x
def get(env: Env, +x: String) -> G.Vec:
  match env:
    case ENil{}:
      G.VNil{}
    case ECon{y, v, rest}:
      get.if(String.eq(x, y), v, get(rest, x))
    case EArr{_, _, rest}:
      get(rest, x)

def set.if(found: Bool, x: String, v: G.Vec, y: String, w: G.Vec, rest: Env, rest2: Env) -> Env:
  match found:
    case True{}:
      ECon{x, v, rest}
    case False{}:
      ECon{y, w, rest2}

# env with x now v
def set(env: Env, +x: String, +v: G.Vec) -> Env:
  match env:
    case ENil{}:
      ECon{x, v, ENil{}}
    case ECon{+y, w, +rest}:
      set.if(String.eq(x, y), x, v, y, w, rest, set(rest, x, v))
    case EArr{y, ws, rest}:
      EArr{y, ws, set(rest, x, v)}

def find.if(found: Bool, v: Var, rest: Maybe<&2, Var>) -> Maybe<&2, Var>:
  match found:
    case True{}:
      Some{v}
    case False{}:
      rest

def find(vs: List<&2, Var>, +x: String) -> Maybe<&2, Var>:
  match vs:
    case Nil{}:
      None{}
    case Con{+v, t}:
      find.if(String.eq(x, Var.name(v)), v, find(t, x))

def var_width(m: Maybe<&2, Var>) -> Nat:
  match m:
    case Some{Var{_, w, _, _, _}}:
      w
    case None{}:
      0n

def var_lo(m: Maybe<&2, Var>) -> Nat:
  match m:
    case Some{Var{_, _, lo, _, _}}:
      lo
    case None{}:
      0n

def var_signed(m: Maybe<&2, Var>) -> Bool:
  match m:
    case Some{Var{_, _, _, s, _}}:
      s
    case None{}:
      False{}

def var_depth(m: Maybe<&2, Var>) -> Nat:
  match m:
    case Some{Var{_, _, _, _, d}}:
      d
    case None{}:
      0n

# Arrays
# ------

def aget.if(found: Bool, ws: Words, rest: Words) -> Words:
  match found:
    case True{}:
      ws
    case False{}:
      rest

# the words of array x
def aget(env: Env, +x: String) -> Words:
  match env:
    case ENil{}:
      WZ{}
    case ECon{_, _, rest}:
      aget(rest, x)
    case EArr{y, ws, rest}:
      aget.if(String.eq(x, y), ws, aget(rest, x))

def aset.if(found: Bool, y: String, ws: Words, old: Words, rest: Env, later: Env) -> Env:
  match found:
    case True{}:
      EArr{y, ws, rest}
    case False{}:
      EArr{y, old, later}

# env with the words of array x now ws
def aset(env: Env, +x: String, +ws: Words) -> Env:
  match env:
    case ENil{}:
      ENil{}
    case ECon{y, v, rest}:
      ECon{y, v, aset(rest, x, ws)}
    case EArr{+y, old, +rest}:
      aset.if(String.eq(x, y), y, ws, old, rest, aset(rest, x, ws))

def levels.go(done: Bool, rest: Nat) -> Nat:
  match done:
    case True{}:
      0n
    case False{}:
      1n+rest

# how many bits an index below n needs (fuel: an upper bound)
def levels(fuel: Nat, +n: Nat) -> Nat:
  match fuel:
    case 0n:
      0n
    case 1n+f:
      levels.go(Nat.is_le(n, 1n), levels(f, Nat.div(Nat.add(n, 1n), 2n)))

def wget.pick(odd: Bool, lo: Words, hi: Words) -> Words:
  match odd:
    case True{}:
      hi
    case False{}:
      lo

def wget.leaf(ws: Words, w: Nat) -> G.Vec:
  match ws:
    case WL{v}:
      v
    case _:
      G.xs(w)

# word k of a trie of depth l (w-bit words; x where none was written)
def wget(l: Nat, +k: Nat, ws: Words, +w: Nat) -> G.Vec:
  match l:
    case 0n:
      wget.leaf(ws, w)
    case 1n+p:
      match ws:
        case WN{lo, hi}:
          wget(p, Nat.div(k, 2n), wget.pick(Nat.is_eq(Nat.mod(k, 2n), 1n), lo, hi), w)
        case _:
          G.xs(w)

def wset.go(odd: Bool, lo: Words, hi: Words, new_lo: Unit -> Words, new_hi: Unit -> Words) -> Words:
  match odd:
    case True{}:
      WN{lo, new_hi(Unit{})}
    case False{}:
      WN{new_lo(Unit{}), hi}

# the trie with word k now v
def wset(l: Nat, +k: Nat, +v: G.Vec, ws: Words) -> Words:
  match l:
    case 0n:
      WL{v}
    case 1n++p:
      match ws:
        case WN{+lo, +hi}:
          wset.go(Nat.is_eq(Nat.mod(k, 2n), 1n), lo, hi, u => wset(p, Nat.div(k, 2n), v, lo), u => wset(p, Nat.div(k, 2n), v, hi))
        case _:
          wset.go(Nat.is_eq(Nat.mod(k, 2n), 1n), WZ{}, WZ{}, u => wset(p, Nat.div(k, 2n), v, WZ{}), u => wset(p, Nat.div(k, 2n), v, WZ{}))

def in_array(+i: G.Vec, +lo: Nat, +depth: Nat) -> Bool:
  Bool.and(G.known(i), Bool.and(Nat.is_le(lo, B.to_nat(G.to_bits(i))), Nat.is_lt(B.to_nat(G.to_bits(i)), Nat.add(lo, depth))))

def aread.go(ok: Bool, +k: Nat, +depth: Nat, ws: Words, +w: Nat) -> G.Vec:
  match ok:
    case True{}:
      wget(levels(64n, depth), k, ws, w)
    case False{}:
      G.xs(w)

# x[i] for an array x: its word at index i; x when i is unknown or outside
# the array (5.2.1)
def aread(+vs: List<&2, Var>, +x: String, +i: G.Vec, +env: Env) -> G.Vec:
  +lo = var_lo(find(vs, x))
  +d = var_depth(find(vs, x))
  aread.go(in_array(i, lo, d), Nat.sub(B.to_nat(G.to_bits(i)), lo), d, aget(env, x), var_width(find(vs, x)))

# the value of a constant expression (a select's bounds, a repeat count):
# hdl/sim/elab.bend admits only literals there
def const(e: A.Expr) -> Nat:
  match e:
    case A.VNum{_, _, v}:
      v
    case _:
      0n

# Operator classes (table 5-22)
# -----------------------------

# how a binary operator treats its operands
type Class is Data:
  Ctx{}       # + - * / % & | ^: both at the context's width and type
  Shift{}     # << >> <<< >>>: left at the context's, count self-determined
  Rel{}       # < <= > >= == !=: both at the wider of the two; 1 bit
  Logic{}     # && ||: both self-determined; 1 bit

def class(o: A.BOp) -> Class:
  match o:
    case A.BLt{}:
      Rel{}
    case A.BLe{}:
      Rel{}
    case A.BGt{}:
      Rel{}
    case A.BGe{}:
      Rel{}
    case A.BEq{}:
      Rel{}
    case A.BNe{}:
      Rel{}
    case A.BLAnd{}:
      Logic{}
    case A.BLOr{}:
      Logic{}
    case A.BShl{}:
      Shift{}
    case A.BShr{}:
      Shift{}
    case A.BSshl{}:
      Shift{}
    case A.BSshr{}:
      Shift{}
    case _:
      Ctx{}

# ~ and unary - are context-determined; the reductions and ! are 1 bit, of a
# self-determined operand
def is_reduce(o: A.UOp) -> Bool:
  match o:
    case A.UNot{}:
      False{}
    case A.UNeg{}:
      False{}
    case _:
      True{}

# Self-determined widths
# ----------------------

def un_width(red: Bool, w: Nat) -> Nat:
  match red:
    case True{}:
      1n
    case False{}:
      w

def bin_width(c: Class, +a: Nat, +b: Nat) -> Nat:
  match c:
    case Ctx{}:
      Nat.max(a, b)
    case Shift{}:
      a
    case Rel{}:
      1n
    case Logic{}:
      1n

def size_or_32(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}:
      n
    case None{}:
      32n

def idx_width.go(d: Nat, w: Nat) -> Nat:
  match d:
    case 0n:
      1n
    case _:
      w

# a bit-select is one bit, an array's word select a word
def idx_width(m: Maybe<&2, Var>) -> Nat:
  match m:
    case Some{Var{_, w, _, _, d}}:
      idx_width.go(d, w)
    case None{}:
      1n

# Selects (5.2.1)
# ---------------

def id_of(e: A.Expr) -> String:
  match e:
    case A.VId{x}:
      x
    case _:
      ""

# the self-determined width of e (of a VCon list: the sum of its parts)
def swidth(+vs: List<&2, Var>, e: A.Expr) -> Nat:
  match e:
    case A.VId{x}:
      var_width(find(vs, x))
    case A.VNum{size, _, _}:
      size_or_32(size)
    case A.VIdx{x, _}:
      idx_width(find(vs, id_of(x)))
    case A.VSli{_, hi, lo}:
      1n+Nat.sub(const(hi), const(lo))
    case A.VUn{o, a}:
      un_width(is_reduce(o), swidth(vs, a))
    case A.VBin{o, a, b}:
      bin_width(class(o), swidth(vs, a), swidth(vs, b))
    case A.VCond{_, a, b}:
      Nat.max(swidth(vs, a), swidth(vs, b))
    case A.VCat{es}:
      swidth(vs, es)
    case A.VRep{n, es}:
      Nat.mul(const(n), swidth(vs, es))
    case A.VSys{_, args}:
      swidth(vs, args)
    case A.VNil{}:
      0n
    case A.VCon{h, t}:
      Nat.add(swidth(vs, h), swidth(vs, t))

# Self-determined signedness
# --------------------------

# an unsized literal in plain decimal is a signed integer; a sized or based
# one is unsigned (3.5.1)
def num_signed(size: Maybe<&2, Nat>, r: A.Radix) -> Bool:
  match size r:
    case None{} A.RDec{}:
      True{}
    case _ _:
      False{}

def un_signed(red: Bool, s: Bool) -> Bool:
  match red:
    case True{}:
      False{}
    case False{}:
      s

def bin_signed(c: Class, a: Bool, b: Bool) -> Bool:
  match c:
    case Ctx{}:
      Bool.and(a, b)
    case Shift{}:
      a
    case Rel{}:
      False{}
    case Logic{}:
      False{}

# whether e is signed, by itself: an identifier as declared, $signed(..)
# signed, $unsigned(..), selects and concatenations unsigned, an operator
# signed when its context-determined operands all are
def ssigned(+vs: List<&2, Var>, e: A.Expr) -> Bool:
  match e:
    case A.VId{x}:
      var_signed(find(vs, x))
    case A.VNum{size, r, _}:
      num_signed(size, r)
    case A.VUn{o, a}:
      un_signed(is_reduce(o), ssigned(vs, a))
    case A.VBin{o, a, b}:
      bin_signed(class(o), ssigned(vs, a), ssigned(vs, b))
    case A.VCond{_, a, b}:
      Bool.and(ssigned(vs, a), ssigned(vs, b))
    case A.VSys{f, _}:
      String.eq(f, "signed")
    case _:
      False{}

# Operators
# ---------

def op_un(o: A.UOp, +a: G.Vec) -> G.Vec:
  match o:
    case A.UNot{}:
      G.not(a)
    case A.UNeg{}:
      G.neg(a)
    case A.ULNot{}:
      G.bit(G.lnot(a))
    case A.URAnd{}:
      G.bit(G.rand(a))
    case A.UROr{}:
      G.bit(G.ror(a))
    case A.URXor{}:
      G.bit(G.rxor(a))

# a context-determined operator; s: the expression is signed
def op_ctx(o: A.BOp, +s: Bool, +a: G.Vec, +b: G.Vec) -> G.Vec:
  match o:
    case A.BAdd{}:
      G.add(a, b)
    case A.BSub{}:
      G.sub(a, b)
    case A.BMul{}:
      G.mul(a, b)
    case A.BDiv{}:
      G.div(s, a, b)
    case A.BMod{}:
      G.mod(s, a, b)
    case A.BAnd{}:
      G.and(a, b)
    case A.BOr{}:
      G.or(a, b)
    case A.BXor{}:
      G.xor(a, b)
    case _:
      G.xs(G.width(a))

# a shift by an unsigned count k; s: the expression is signed (>>> fills
# with the sign only then)
def op_shift(o: A.BOp, +s: Bool, +a: G.Vec, +k: G.Vec) -> G.Vec:
  match o:
    case A.BShl{}:
      G.shl(a, k)
    case A.BSshl{}:
      G.shl(a, k)
    case A.BShr{}:
      G.shr(a, k)
    case A.BSshr{}:
      G.ashr(s, a, k)
    case _:
      G.xs(G.width(a))

# a relational or logical operator; s: its operands are both signed
def op_rel(o: A.BOp, +s: Bool, +a: G.Vec, +b: G.Vec) -> G.L:
  match o:
    case A.BLt{}:
      G.lt(s, a, b)
    case A.BGt{}:
      G.lt(s, b, a)
    case A.BLe{}:
      G.not1(G.lt(s, b, a))
    case A.BGe{}:
      G.not1(G.lt(s, a, b))
    case A.BEq{}:
      G.eq(a, b)
    case A.BNe{}:
      G.not1(G.eq(a, b))
    case A.BLAnd{}:
      G.land(a, b)
    case A.BLOr{}:
      G.lor(a, b)
    case _:
      G.LX{}

def select1.go(ok: Bool, i: Nat, v: G.Vec) -> G.L:
  match ok:
    case True{}:
      G.index(i, v)
    case False{}:
      G.LX{}

# x[i], i counted in x's declared indices: x when i is unknown or outside x
def select1(+lo: Nat, +i: G.Vec, v: G.Vec) -> G.Vec:
  +n = B.to_nat(G.to_bits(i))
  G.bit(select1.go(Bool.and(G.known(i), Nat.is_le(lo, n)), Nat.sub(n, lo), v))

# x[hi:lo], in x's declared indices
def selectn(+base: Nat, +hi: Nat, +lo: Nat, v: G.Vec) -> G.Vec:
  G.slice(Nat.sub(lo, base), 1n+Nat.sub(hi, lo), v)

def rep(n: Nat, +v: G.Vec) -> G.Vec:
  match n:
    case 0n:
      G.VNil{}
    case 1n+p:
      G.cat(rep(p, v), v)

# Evaluation
# ----------

# x[i]: a bit of a net or variable, or a word of an array
def eval.idx(d: Nat, +vs: List<&2, Var>, +x: String, +i: G.Vec, +env: Env) -> G.Vec:
  match d:
    case 0n:
      select1(var_lo(find(vs, x)), i, get(env, x))
    case _:
      aread(vs, x, i, env)

def eval.un(+o: A.UOp, red: Bool, ctx: Unit -> G.Vec, self: Unit -> G.Vec, +w: Nat, +s: Bool) -> G.Vec:
  match red:
    case True{}:
      G.resize(w, s, op_un(o, self(Unit{})))
    case False{}:
      op_un(o, ctx(Unit{}))

def eval.bin(+o: A.BOp, c: Class, ctx_a: Unit -> G.Vec, ctx_b: Unit -> G.Vec, rel_a: Unit -> G.Vec, rel_b: Unit -> G.Vec, self_a: Unit -> G.Vec, self_b: Unit -> G.Vec, +rs: Bool, +w: Nat, +s: Bool) -> G.Vec:
  match c:
    case Ctx{}:
      op_ctx(o, s, ctx_a(Unit{}), ctx_b(Unit{}))
    case Shift{}:
      op_shift(o, s, ctx_a(Unit{}), self_b(Unit{}))
    case Rel{}:
      G.resize(w, s, G.bit(op_rel(o, rs, rel_a(Unit{}), rel_b(Unit{}))))
    case Logic{}:
      G.resize(w, s, G.bit(op_rel(o, rs, self_a(Unit{}), self_b(Unit{}))))

# e at width w, its type propagated as s (step 3 above); a VCon list is the
# concatenation of its parts, each self-determined, the first the most
# significant
def eval(+vs: List<&2, Var>, +env: Env, e: A.Expr, +w: Nat, +s: Bool) -> G.Vec:
  match e:
    case A.VId{+x}:
      G.resize(w, s, get(env, x))
    case A.VNum{size, _, v}:
      G.resize(w, s, G.of_nat(size_or_32(size), v))
    case A.VIdx{+x, +i}:
      G.resize(w, s, eval.idx(var_depth(find(vs, id_of(x))), vs, id_of(x), eval(vs, env, i, swidth(vs, i), ssigned(vs, i)), env))
    case A.VSli{+x, hi, lo}:
      G.resize(w, s, selectn(var_lo(find(vs, id_of(x))), const(hi), const(lo), get(env, id_of(x))))
    case A.VUn{+o, +a}:
      eval.un(o, is_reduce(o), u => eval(vs, env, a, w, s), u => eval(vs, env, a, swidth(vs, a), ssigned(vs, a)), w, s)
    case A.VBin{+o, +a, +b}:
      +n = Nat.max(swidth(vs, a), swidth(vs, b))
      +rs = Bool.and(ssigned(vs, a), ssigned(vs, b))
      eval.bin(o, class(o), u => eval(vs, env, a, w, s), u => eval(vs, env, b, w, s), u => eval(vs, env, a, n, rs), u => eval(vs, env, b, n, rs), u => eval(vs, env, a, swidth(vs, a), ssigned(vs, a)), u => eval(vs, env, b, swidth(vs, b), ssigned(vs, b)), rs, w, s)
    case A.VCond{+c, a, b}:
      G.cond(G.truth(eval(vs, env, c, swidth(vs, c), ssigned(vs, c))), eval(vs, env, a, w, s), eval(vs, env, b, w, s))
    case A.VCat{es}:
      G.resize(w, s, eval(vs, env, es, 0n, False{}))
    case A.VRep{n, es}:
      G.resize(w, s, rep(const(n), eval(vs, env, es, 0n, False{})))
    case A.VSys{_, +args}:
      G.resize(w, s, eval(vs, env, args, swidth(vs, args), ssigned(vs, args)))
    case A.VNil{}:
      G.VNil{}
    case A.VCon{+h, t}:
      G.cat(eval(vs, env, t, 0n, False{}), eval(vs, env, h, swidth(vs, h), ssigned(vs, h)))

# Assignments and conditions
# --------------------------

# the value an assignment gives an n-bit left side: the right side at the
# wider of the two widths, under its own type, truncated to n bits
def assigned(+vs: List<&2, Var>, +env: Env, +rhs: A.Expr, +n: Nat) -> G.Vec:
  G.ext(n, G.L0{}, eval(vs, env, rhs, Nat.max(n, swidth(vs, rhs)), ssigned(vs, rhs)))

def holds.go(b: G.L) -> Bool:
  match b:
    case G.L1{}:
      True{}
    case _:
      False{}

# whether an if's condition holds: its value is nonzero and known (9.4: 0,
# x and z all take the else branch)
def holds(+vs: List<&2, Var>, +env: Env, +c: A.Expr) -> Bool:
  holds.go(G.truth(eval(vs, env, c, swidth(vs, c), ssigned(vs, c))))

# the names e reads
def reads(e: A.Expr) -> List<&2, String>:
  match e:
    case A.VId{x}:
      [x]
    case A.VNum{_, _, _}:
      Nil{}
    case A.VIdx{x, i}:
      List.append(&2, String, reads(x), reads(i))
    case A.VSli{x, _, _}:
      reads(x)
    case A.VUn{_, a}:
      reads(a)
    case A.VBin{_, a, b}:
      List.append(&2, String, reads(a), reads(b))
    case A.VCond{c, a, b}:
      List.append(&2, String, reads(c), List.append(&2, String, reads(a), reads(b)))
    case A.VCat{es}:
      reads(es)
    case A.VRep{_, es}:
      reads(es)
    case A.VSys{_, args}:
      reads(args)
    case A.VNil{}:
      Nil{}
    case A.VCon{h, t}:
      List.append(&2, String, reads(h), reads(t))

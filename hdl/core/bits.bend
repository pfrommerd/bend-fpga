# hdl/core/bits.bend: two-state bit vectors, the values of the DSL's core.
#
# A vector is BV{n, w}: n bits, held as an n-bit Word (least significant
# bit first). Every operator is the n-bit Word operator of hdl/bits.bend
# (the operators an ISA spec is written with), at the width of its left
# operand: the core only builds operators whose operands have equal widths
# (Check.ok), so the right operand is cast to that width, which computes to
# nothing when the widths agree.
#
# Defining them this way makes a design's semantics compute to the same
# terms as a spec's, even on values nothing is known about (a register
# read, a quotient): a proof that a design implements a spec is then
# mostly computation (testbeds/lc4).

import Base
import ../bits.bend as W

type Bits is Data:
  BV{n: Nat, w: Word(n)}

def width(v: Bits) -> Nat:
  match v:
    case BV{n, _}:
      n

# Widths
# ------

def nat_eq.s(-a: Nat, -b: Nat, r: Maybe<&2, {a == b : Nat}>) -> Maybe<&2, {1n+a == 1n+b : Nat}>:
  match r:
    case None{}:
      None{}
    case Some{e}:
      Some{Equal.cong(Nat, Nat, x => 1n+x, a, b, e)}

# a proof that a and b are equal, when they are
def nat_eq(a: Nat, b: Nat) -> Maybe<&2, {a == b : Nat}>:
  match a b:
    case 0n 0n:
      Some{{==}}
    case 1n+p 1n+q:
      nat_eq.s(p, q, nat_eq(p, q))
    case _ _:
      None{}

def cast.go(+m: Nat, +n: Nat, +w: Word(m), r: Maybe<&2, {m == n : Nat}>) -> Word(n):
  match r:
    case Some{e}:
      %e : Word(_)
      w
    case None{}:
      W.zext(m, n, w)

# w as an n-bit Word: itself when it has n bits, else zero-extended or
# truncated
def cast(+m: Nat, +n: Nat, +w: Word(m)) -> Word(n):
  cast.go(m, n, w, nat_eq(m, n))

# v's bits as an n-bit Word
def word(+n: Nat, v: Bits) -> Word(n):
  match v:
    case BV{+m, +w}:
      cast(m, n, w)

# Constructing
# ------------

def zeros(+n: Nat) -> Bits:
  BV{n, W.zero(n)}

def bit(b: Bool) -> Bits:
  BV{1n, WCon{b, WNil{}}}

# the low n bits of k
def of_nat(+n: Nat, +k: Nat) -> Bits:
  BV{n, W.of_nat(n, k)}

def to_nat(v: Bits) -> Nat:
  match v:
    case BV{n, w}:
      W.to_nat(n, w)

# bit k of v (0 past its top)
def get_bit(+k: Nat, v: Bits) -> Bool:
  match v:
    case BV{n, w}:
      W.bit(k, n, w)

def msb(v: Bits) -> Bool:
  match v:
    case BV{n, w}:
      W.msb(n, w)

# the bits k, k+1, .. of w, n of them, each read on its own (the result has
# n bits whatever is known of w)
def sample.go(n: Nat, +k: Nat, +v: Bits) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{get_bit(k, v), sample.go(p, 1n+k, v)}

# v read as n bits, bit by bit: what an n-bit input port sees of the value
# a bench drives (0 above the value's top)
def sample(+n: Nat, +v: Bits) -> Bits:
  BV{n, sample.go(n, 0n, v)}

# Operators, as the Word operators of hdl/bits.bend
# -------------------------------------------------

def not(v: Bits) -> Bits:
  match v:
    case BV{+n, w}:
      BV{n, W.not(n, w)}

def and(a: Bits, +b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.and(n, w, word(n, b))}

def or(a: Bits, +b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.or(n, w, word(n, b))}

def xor(a: Bits, +b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.xor(n, w, word(n, b))}

def add(a: Bits, +b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.add(n, w, word(n, b))}

def sub(a: Bits, +b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.sub(n, w, word(n, b))}

def neg(a: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.sub(n, W.zero(n), w)}

def mul(a: Bits, +b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.mul(n, w, word(n, b))}

# a / b and a % b, unsigned; both 0 when b is 0
def udiv(a: Bits, +b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.udiv(n, w, word(n, b))}

def umod(a: Bits, +b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.umod(n, w, word(n, b))}

def eq(a: Bits, +b: Bits) -> Bool:
  match a:
    case BV{+n, w}:
      W.eq(n, w, word(n, b))

def ult(a: Bits, +b: Bits) -> Bool:
  match a:
    case BV{+n, w}:
      Cmp.is_lt(W.ucmp(n, w, word(n, b)))

def ugt(a: Bits, +b: Bits) -> Bool:
  match a:
    case BV{+n, w}:
      Cmp.is_gt(W.ucmp(n, w, word(n, b)))

def slt(a: Bits, +b: Bits) -> Bool:
  match a:
    case BV{+n, +w}:
      Cmp.is_lt(W.scmp(n, w, word(n, b)))

def sgt(a: Bits, +b: Bits) -> Bool:
  match a:
    case BV{+n, +w}:
      Cmp.is_gt(W.scmp(n, w, word(n, b)))

# a shifted by the unsigned count b (vacated bits 0, or the sign for sshr)
def shl(a: Bits, b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.shl_by(to_nat(b), n, w)}

def shr(a: Bits, b: Bits) -> Bits:
  match a:
    case BV{+n, w}:
      BV{n, W.srl_by(to_nat(b), n, w)}

def sshr(a: Bits, b: Bits) -> Bits:
  match a:
    case BV{+n, +w}:
      BV{n, W.sra_by(to_nat(b), n, w)}

def is_zero(v: Bits) -> Bool:
  match v:
    case BV{n, w}:
      W.is_zero(n, w)

def truth.one(p: Nat, +w: Word(1n+p)) -> Bool:
  match p:
    case 0n:
      W.lsb(1n, w)
    case 1n+q:
      Bool.not(W.is_zero(2n+q, w))

def truth.go(n: Nat, +w: Word(n)) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      truth.one(p, w)

# a 1-bit vector is true when its bit is; a wider one when any bit is
def truth(v: Bits) -> Bool:
  match v:
    case BV{+n, +w}:
      truth.go(n, w)

# c ? a : b
def pick(c: Bool, a: Bits, b: Bits) -> Bits:
  match c:
    case True{}:
      a
    case False{}:
      b

# Shape
# -----

# {hi, lo}: lo fills the low bits
def cat(lo: Bits, hi: Bits) -> Bits:
  match lo hi:
    case BV{+n, x} BV{+m, y}:
      BV{Nat.add(n, m), W.cat(n, m, x, y)}

def slice.one(+p: Nat, +lo: Nat, +n: Nat, +w: Word(n)) -> Bits:
  match p:
    case 0n:
      BV{1n, WCon{W.bit(lo, n, w), WNil{}}}
    case _:
      BV{1n+p, W.slice(n, lo, 1n+p, w)}

def slice.go(+len: Nat, +lo: Nat, +n: Nat, +w: Word(n)) -> Bits:
  match len:
    case 1n+p:
      slice.one(p, lo, n, w)
    case _:
      BV{len, W.slice(n, lo, len, w)}

# len bits of v from bit lo up; 0 past the top (one bit: v[lo], as W.bit)
def slice(+lo: Nat, +len: Nat, v: Bits) -> Bits:
  match v:
    case BV{+n, +w}:
      slice.go(len, lo, n, w)

# v with k zeros on top
def zext(+k: Nat, v: Bits) -> Bits:
  match v:
    case BV{+n, w}:
      BV{Nat.add(n, k), W.zext(n, Nat.add(n, k), w)}

# v with k copies of its sign on top
def sext(+k: Nat, v: Bits) -> Bits:
  match v:
    case BV{+n, +w}:
      BV{Nat.add(n, k), W.sext(n, Nat.add(n, k), w)}

# Reductions
# ----------

def any(v: Bits) -> Bool:
  Bool.not(is_zero(v))

def all(v: Bits) -> Bool:
  match v:
    case BV{+n, w}:
      W.is_zero(n, W.not(n, w))

def parity.go(n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Bool.xor(h, parity.go(p, t))

def parity(v: Bits) -> Bool:
  match v:
    case BV{n, w}:
      parity.go(n, w)

def same.w(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  W.eq(n, a, b)

# a and b are the same vector, widths included
def same(a: Bits, b: Bits) -> Bool:
  match a b:
    case BV{+n, x} BV{+m, y}:
      Bool.and(Nat.is_eq(n, m), W.eq(n, x, cast(m, n, y)))

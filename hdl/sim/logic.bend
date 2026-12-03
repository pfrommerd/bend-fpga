# hdl/sim/logic.bend: Verilog's four-state values and the operators on them,
# as IEEE 1364-2005 defines them (section 4.1 for the value set, 5.1 for the
# operators).
#
# A vector is a list of bits, least significant first; its width is its
# length. Operators here take operands already brought to the width the
# expression rules give them (hdl/sim/expr.bend).

import Base
import ../core/bits.bend as B

# Values (4.1)
# ------------

type L is Data:
  L0{}
  L1{}
  LX{}
  LZ{}

type Vec is Data:
  VNil{}
  VCon{h: L, t: Vec}

def width(v: Vec) -> Nat:
  match v:
    case VNil{}:
      0n
    case VCon{_, t}:
      1n+width(t)

def fill(n: Nat, +b: L) -> Vec:
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      VCon{b, fill(p, b)}

def xs(n: Nat) -> Vec:
  fill(n, LX{})

def of_bool(b: Bool) -> L:
  match b:
    case True{}:
      L1{}
    case False{}:
      L0{}

def bit(b: L) -> Vec:
  VCon{b, VNil{}}

def of_word(n: Nat, w: Word(n)) -> Vec:
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      match w:
        case WCon{h, t}:
          VCon{of_bool(h), of_word(p, t)}

# a two-state vector, as a four-state one
def of_bits(v: B.Bits) -> Vec:
  match v:
    case B.BV{n, w}:
      of_word(n, w)

# the low n bits of k
def of_nat(n: Nat, +k: Nat) -> Vec:
  of_bits(B.of_nat(n, k))

def is_known(b: L) -> Bool:
  match b:
    case L0{}:
      True{}
    case L1{}:
      True{}
    case _:
      False{}

def known(v: Vec) -> Bool:
  match v:
    case VNil{}:
      True{}
    case VCon{h, t}:
      Bool.and(is_known(h), known(t))

def to_bits.bit(b: L) -> Bool:
  match b:
    case L1{}:
      True{}
    case _:
      False{}

def hd(v: Vec) -> L:
  match v:
    case VNil{}:
      L0{}
    case VCon{h, _}:
      h

def tl(v: Vec) -> Vec:
  match v:
    case VNil{}:
      VNil{}
    case VCon{_, t}:
      t

def to_word(n: Nat, +v: Vec) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{to_bits.bit(hd(v)), to_word(p, tl(v))}

# a vector with no x or z bits, as a two-state one (x and z read as 0)
def to_bits(+v: Vec) -> B.Bits:
  B.BV{width(v), to_word(width(v), v)}

def msb.go(t: Vec, h: L) -> L:
  match t:
    case VNil{}:
      h
    case VCon{h2, t2}:
      msb.go(t2, h2)

# the most significant bit; 0 on the empty vector
def msb(v: Vec) -> L:
  match v:
    case VNil{}:
      L0{}
    case VCon{h, t}:
      msb.go(t, h)

def same_bit(a: L, b: L) -> Bool:
  match a b:
    case L0{} L0{}:
      True{}
    case L1{} L1{}:
      True{}
    case LX{} LX{}:
      True{}
    case LZ{} LZ{}:
      True{}
    case _ _:
      False{}

# a and b are the same vector, bit for bit (x and z included)
def same(a: Vec, b: Vec) -> Bool:
  match a b:
    case VNil{} VNil{}:
      True{}
    case VCon{h1, t1} VCon{h2, t2}:
      Bool.and(same_bit(h1, h2), same(t1, t2))
    case _ _:
      False{}

# Resizing (5.4.1, 5.5.2)
# -----------------------

# v resized to n bits: truncated, or its top padded with fill
def ext(n: Nat, +f: L, v: Vec) -> Vec:
  match n:
    case 0n:
      VNil{}
    case 1n+p:
      match v:
        case VNil{}:
          VCon{f, ext(p, f, VNil{})}
        case VCon{h, t}:
          VCon{h, ext(p, f, t)}

# v brought to n bits: sign-extended when signed (the sign bit copied, x or
# z included), else zero-extended
def resize(n: Nat, signed: Bool, +v: Vec) -> Vec:
  match signed:
    case True{}:
      ext(n, msb(v), v)
    case False{}:
      ext(n, L0{}, v)

# {hi, lo}
def cat(lo: Vec, hi: Vec) -> Vec:
  match lo:
    case VNil{}:
      hi
    case VCon{h, t}:
      VCon{h, cat(t, hi)}

# Bitwise operators (5.1.10, tables 5-12 to 5-16): z reads as x
# -------------------------------------------------------------

def not1(a: L) -> L:
  match a:
    case L0{}:
      L1{}
    case L1{}:
      L0{}
    case _:
      LX{}

def and1(a: L, b: L) -> L:
  match a b:
    case L0{} _:
      L0{}
    case _ L0{}:
      L0{}
    case L1{} L1{}:
      L1{}
    case _ _:
      LX{}

def or1(a: L, b: L) -> L:
  match a b:
    case L1{} _:
      L1{}
    case _ L1{}:
      L1{}
    case L0{} L0{}:
      L0{}
    case _ _:
      LX{}

def xor1(a: L, b: L) -> L:
  match a b:
    case L0{} L0{}:
      L0{}
    case L0{} L1{}:
      L1{}
    case L1{} L0{}:
      L1{}
    case L1{} L1{}:
      L0{}
    case _ _:
      LX{}

def not(a: Vec) -> Vec:
  match a:
    case VNil{}:
      VNil{}
    case VCon{h, t}:
      VCon{not1(h), not(t)}

def and(a: Vec, +b: Vec) -> Vec:
  match a:
    case VNil{}:
      VNil{}
    case VCon{h, t}:
      VCon{and1(h, hd(b)), and(t, tl(b))}

def or(a: Vec, +b: Vec) -> Vec:
  match a:
    case VNil{}:
      VNil{}
    case VCon{h, t}:
      VCon{or1(h, hd(b)), or(t, tl(b))}

def xor(a: Vec, +b: Vec) -> Vec:
  match a:
    case VNil{}:
      VNil{}
    case VCon{h, t}:
      VCon{xor1(h, hd(b)), xor(t, tl(b))}

def xnor(a: Vec, +b: Vec) -> Vec:
  not(xor(a, b))

# Reduction operators (5.1.11)
# ----------------------------

def rand(a: Vec) -> L:
  match a:
    case VNil{}:
      L1{}
    case VCon{h, t}:
      and1(h, rand(t))

def ror(a: Vec) -> L:
  match a:
    case VNil{}:
      L0{}
    case VCon{h, t}:
      or1(h, ror(t))

def rxor(a: Vec) -> L:
  match a:
    case VNil{}:
      L0{}
    case VCon{h, t}:
      xor1(h, rxor(t))

# Logical operators (5.1.9): an operand is true when a bit is 1, false when
# every bit is 0, and x otherwise
# ------------------------------------------------------------------------

def truth(a: Vec) -> L:
  ror(a)

def lnot(a: Vec) -> L:
  not1(truth(a))

def land(a: Vec, b: Vec) -> L:
  and1(truth(a), truth(b))

def lor(a: Vec, b: Vec) -> L:
  or1(truth(a), truth(b))

# Arithmetic operators (5.1.5): if any operand bit is x or z, the whole
# result is x; otherwise two's complement arithmetic modulo 2^width
# ---------------------------------------------------------------------

def if_known(k: Bool, +n: Nat, v: B.Bits) -> Vec:
  match k:
    case True{}:
      of_bits(v)
    case False{}:
      xs(n)

def arith2(k: Bool, +n: Nat, v: B.Bits) -> Vec:
  if_known(k, n, v)

def add(+a: Vec, +b: Vec) -> Vec:
  arith2(Bool.and(known(a), known(b)), width(a), B.add(to_bits(a), to_bits(b)))

def sub(+a: Vec, +b: Vec) -> Vec:
  arith2(Bool.and(known(a), known(b)), width(a), B.sub(to_bits(a), to_bits(b)))

def mul(+a: Vec, +b: Vec) -> Vec:
  arith2(Bool.and(known(a), known(b)), width(a), B.mul(to_bits(a), to_bits(b)))

def neg(+a: Vec) -> Vec:
  arith2(known(a), width(a), B.neg(to_bits(a)))

def magnitude.go(neg: Bool, +v: B.Bits) -> Nat:
  match neg:
    case True{}:
      B.to_nat(B.neg(v))
    case False{}:
      B.to_nat(v)

# |v| as a Nat, v two's complement when signed
def magnitude(signed: Bool, +v: B.Bits) -> Nat:
  match signed:
    case True{}:
      magnitude.go(B.msb(v), v)
    case False{}:
      B.to_nat(v)

def negate_if(c: Bool, +v: B.Bits) -> B.Bits:
  match c:
    case True{}:
      B.neg(v)
    case False{}:
      v

# a / b and a % b: x when b is 0 (5.1.5); signed division truncates toward
# zero, and the remainder takes the sign of the dividend
def div(+signed: Bool, +a: Vec, +b: Vec) -> Vec:
  +ba = to_bits(a)
  +bb = to_bits(b)
  +n = width(a)
  arith2(Bool.and(Bool.and(known(a), known(b)), Bool.not(B.is_zero(bb))), n,
    negate_if(Bool.and(signed, Bool.xor(B.msb(ba), B.msb(bb))), B.of_nat(n, Nat.div(magnitude(signed, ba), magnitude(signed, bb)))))

def mod(+signed: Bool, +a: Vec, +b: Vec) -> Vec:
  +ba = to_bits(a)
  +bb = to_bits(b)
  +n = width(a)
  arith2(Bool.and(Bool.and(known(a), known(b)), Bool.not(B.is_zero(bb))), n,
    negate_if(Bool.and(signed, B.msb(ba)), B.of_nat(n, Nat.mod(magnitude(signed, ba), magnitude(signed, bb)))))

# Relational and equality operators (5.1.7, 5.1.8)
# ------------------------------------------------

def lt_bits(signed: Bool, +a: B.Bits, +b: B.Bits) -> Bool:
  match signed:
    case True{}:
      B.slt(a, b)
    case False{}:
      B.ult(a, b)

def lt.go(k: Bool, r: Bool) -> L:
  match k:
    case True{}:
      of_bool(r)
    case False{}:
      LX{}

# a < b: x if any operand bit is x or z
def lt(signed: Bool, +a: Vec, +b: Vec) -> L:
  lt.go(Bool.and(known(a), known(b)), lt_bits(signed, to_bits(a), to_bits(b)))

def differs.bit(a: L, b: L) -> Bool:
  match a b:
    case L0{} L1{}:
      True{}
    case L1{} L0{}:
      True{}
    case _ _:
      False{}

# a bit position where a and b are both known and differ
def differs(a: Vec, +b: Vec) -> Bool:
  match a:
    case VNil{}:
      False{}
    case VCon{h, t}:
      Bool.or(differs.bit(h, hd(b)), differs(t, tl(b)))

def eq.go(d: Bool, k: Bool) -> L:
  match d:
    case True{}:
      L0{}
    case False{}:
      match k:
        case True{}:
          L1{}
        case False{}:
          LX{}

# a == b: 0 when a known bit differs; else x when a bit is x or z (the
# relation is ambiguous); else 1
def eq(+a: Vec, +b: Vec) -> L:
  eq.go(differs(a, b), Bool.and(known(a), known(b)))

# Shift operators (5.1.12): the count is unsigned; if it has an x or z bit
# the result is x. Vacated bits are 0, except that >>> fills with the sign
# when the expression is signed.
# ------------------------------------------------------------------------

def shl.go(k: Nat, +a: Vec) -> Vec:
  match k:
    case 0n:
      a
    case 1n+p:
      shl.go(p, ext(width(a), L0{}, VCon{L0{}, a}))

def shr.go(k: Nat, +f: L, +a: Vec) -> Vec:
  match k:
    case 0n:
      a
    case 1n+p:
      shr.go(p, f, ext(width(a), f, tl(a)))

def count(+a: Vec, +s: Vec) -> Nat:
  Nat.min(B.to_nat(to_bits(s)), width(a))

def shift.if(k: Bool, +n: Nat, v: Vec) -> Vec:
  match k:
    case True{}:
      v
    case False{}:
      xs(n)

def shl(+a: Vec, +s: Vec) -> Vec:
  shift.if(known(s), width(a), shl.go(count(a, s), a))

def shr(+a: Vec, +s: Vec) -> Vec:
  shift.if(known(s), width(a), shr.go(count(a, s), L0{}, a))

def ashr.fill(signed: Bool, m: L) -> L:
  match signed:
    case True{}:
      m
    case False{}:
      L0{}

# a >>> s: the sign fills the top when the expression is signed
def ashr(signed: Bool, +a: Vec, +s: Vec) -> Vec:
  shift.if(known(s), width(a), shr.go(count(a, s), ashr.fill(signed, msb(a)), a))

# The conditional operator (5.1.13, table 5-21): an ambiguous condition
# merges both results, bit by bit: equal 0s or 1s stay, the rest are x
# --------------------------------------------------------------------

def merge1(a: L, b: L) -> L:
  match a b:
    case L0{} L0{}:
      L0{}
    case L1{} L1{}:
      L1{}
    case _ _:
      LX{}

def merge(a: Vec, +b: Vec) -> Vec:
  match a:
    case VNil{}:
      VNil{}
    case VCon{h, t}:
      VCon{merge1(h, hd(b)), merge(t, tl(b))}

def cond(c: L, +a: Vec, +b: Vec) -> Vec:
  match c:
    case L1{}:
      a
    case L0{}:
      b
    case _:
      merge(a, b)

# Edges (9.7.2, table 9-2), on the least significant bit
# ------------------------------------------------------

def posedge(a: L, b: L) -> Bool:
  match a b:
    case L0{} L1{}:
      True{}
    case L0{} LX{}:
      True{}
    case L0{} LZ{}:
      True{}
    case LX{} L1{}:
      True{}
    case LZ{} L1{}:
      True{}
    case _ _:
      False{}

def negedge(a: L, b: L) -> Bool:
  match a b:
    case L1{} L0{}:
      True{}
    case L1{} LX{}:
      True{}
    case L1{} LZ{}:
      True{}
    case LX{} L0{}:
      True{}
    case LZ{} L0{}:
      True{}
    case _ _:
      False{}

def index.top(v: Vec) -> L:
  match v:
    case VNil{}:
      LX{}
    case VCon{h, _}:
      h

# Selects (5.2.1): a bit outside the vector reads x
# -------------------------------------------------

# bit i of v, x past the top
def index(i: Nat, v: Vec) -> L:
  match i:
    case 0n:
      index.top(v)
    case 1n+p:
      match v:
        case VNil{}:
          LX{}
        case VCon{_, t}:
          index(p, t)

# len bits of v from bit lo up, x past the top
def slice(lo: Nat, len: Nat, v: Vec) -> Vec:
  match lo:
    case 0n:
      ext(len, LX{}, v)
    case 1n+p:
      match v:
        case VNil{}:
          xs(len)
        case VCon{_, t}:
          slice(p, len, t)

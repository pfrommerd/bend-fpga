# hdl/hw/hw.bend: the hardware DSL.
#
# A circuit is a set of pure Bend functions over wires. A wire (W) is an
# expression of bits: a constant, an input port, a register, a memory read,
# or an operator applied to wires. There is no monad and no statement: a
# design is the list of what drives its registers, memories and outputs.
#
#   def en() -> H.W:       H.input("en", 1n)          # an input port
#   def count() -> H.W:    H.reg("count", 4n)         # a register
#   def next() -> H.W:     H.mux(clr(), H.k(4n, 0n), H.mux(en(), (count() + H.k(4n, 1n) : H.W), count()))
#   def design() -> H.Design:
#     H.design("counter", [H.port(en()), H.port(clr()), H.next(count(), 0n, next()), H.out("q", count())])
#
# Each signal is a top-level def, so it may be used anywhere, any number of
# times. Feedback goes through registers only: a register's next value is
# a wire over the current values (this is Kôika's discipline, and what
# Bend's strict, total functions allow; Lava's lazy knots are not). Each
# register and memory has exactly one driver, and conditionals are wires
# (mux, cond, table), so there is no "last assignment wins".
#
# Widths are carried by the wires, not by their types: operator sugar
# works on a plain type, so `(a + b : H.W)` is a wire, as are `- * / %`,
# `.&. .|. .^.`, `<< >>` by a constant Nat, and the unsigned comparisons
# `< <= > >=`. Every binary operator wants operands of one width, and
# wraps around at it (Verilog's a + b in a context as wide as a); a
# comparison is one bit. The compiler's checker (hdl/core/check.bend)
# rejects a design whose widths disagree.
#
# Sharing: a wire used twice is computed twice unless it is named:
# name("x", e) is e, computed once into a Verilog wire x. Names are the
# identity in the semantics (hdl/hw/sem.bend), so proofs never see them;
# a name must name one wire (lower keeps the first definition it meets).
#
# lower(d) builds the core design (hdl/core/ir.bend) that the compiler
# turns into Verilog: one comb signal per name, per output, and per wire
# that must be named for Verilog to slice it; one assignment each.

import Base
import ../core/bits.bend as B
import ../core/ir.bend as I

# Wires
# -----

type W is Data:
  Lit{n: Nat, v: Nat}               # the n-bit constant v (its low n bits)
  In{x: String, n: Nat}             # the n-bit input port x
  Reg{x: String, n: Nat}            # the n-bit register x
  Un{op: I.Op1, a: W}
  Bin{op: I.Op2, a: W, b: W}
  Mux{c: W, a: W, b: W}             # c ? a : b (c true when any bit is set)
  Cat{lo: W, hi: W}                 # {hi, lo}
  Slice{lo: Nat, len: Nat, a: W}    # a[lo+len-1 : lo]
  Zext{k: Nat, a: W}                # a with k zeros on top
  Sext{k: Nat, a: W}                # a with k copies of its sign on top
  MRead{m: String, w: Nat, a: W}    # the w-bit word of memory m at address a
  Name{x: String, a: W}             # a, computed once into the wire x

def width.un(op: I.Op1, +n: Nat) -> Nat:
  match op:
    case I.Not{}:
      n
    case I.Neg{}:
      n
    case _:
      1n

def width.bin(op: I.Op2, +n: Nat) -> Nat:
  match op:
    case I.Eq{}:
      1n
    case I.Ne{}:
      1n
    case I.Ult{}:
      1n
    case I.Ugt{}:
      1n
    case I.Slt{}:
      1n
    case I.Sgt{}:
      1n
    case _:
      n

# the width of a wire (what it is when its widths agree; the checker
# rejects a design where they do not)
def width(e: W) -> Nat:
  match e:
    case Lit{n, _}:
      n
    case In{_, n}:
      n
    case Reg{_, n}:
      n
    case Un{op, a}:
      width.un(op, width(a))
    case Bin{op, a, _}:
      width.bin(op, width(a))
    case Mux{_, a, _}:
      width(a)
    case Cat{lo, hi}:
      Nat.add(width(lo), width(hi))
    case Slice{_, len, _}:
      len
    case Zext{k, a}:
      Nat.add(width(a), k)
    case Sext{k, a}:
      Nat.add(width(a), k)
    case MRead{_, w, _}:
      w
    case Name{_, a}:
      width(a)

# Making wires
# ------------

# the n-bit constant v (its low n bits)
def k(+n: Nat, +v: Nat) -> W:
  Lit{n, v}

# a 1-bit constant
def bool(b: Bool) -> W:
  match b:
    case True{}:
      Lit{1n, 1n}
    case False{}:
      Lit{1n, 0n}

def one() -> W:
  bool(True{})

def zero() -> W:
  bool(False{})

# the n-bit input port x
def input(x: String, n: Nat) -> W:
  In{x, n}

# the n-bit register x (its next value is declared with next)
def reg(x: String, n: Nat) -> W:
  Reg{x, n}

# e, computed once into the Verilog wire x
def name(x: String, e: W) -> W:
  Name{x, e}

# Operators
# ---------
#
# The W.* names are what Bend's operator sugar calls: inside (.. : H.W),
# a + b is W.add(a, b), a << 3n is W.shln(a, 3n), a < b is W.is_lt(a, b).

def W.add(a: W, b: W) -> W:
  Bin{I.Add{}, a, b}

def W.sub(a: W, b: W) -> W:
  Bin{I.Sub{}, a, b}

def W.mul(a: W, b: W) -> W:
  Bin{I.Mul{}, a, b}

# unsigned; 0 when b is 0
def W.div(a: W, b: W) -> W:
  Bin{I.Udiv{}, a, b}

# unsigned; 0 when b is 0
def W.mod(a: W, b: W) -> W:
  Bin{I.Umod{}, a, b}

def W.and(a: W, b: W) -> W:
  Bin{I.And{}, a, b}

def W.or(a: W, b: W) -> W:
  Bin{I.Or{}, a, b}

def W.xor(a: W, b: W) -> W:
  Bin{I.Xor{}, a, b}

# a shifted by a constant: an 8-bit count
def W.shln(a: W, +s: Nat) -> W:
  Bin{I.Shl{}, a, k(8n, s)}

def W.shrn(a: W, +s: Nat) -> W:
  Bin{I.Shr{}, a, k(8n, s)}

def W.is_eq(a: W, b: W) -> W:
  Bin{I.Eq{}, a, b}

def W.is_ne(a: W, b: W) -> W:
  Bin{I.Ne{}, a, b}

def W.is_lt(a: W, b: W) -> W:
  Bin{I.Ult{}, a, b}

def W.is_gt(a: W, b: W) -> W:
  Bin{I.Ugt{}, a, b}

def W.is_le(a: W, b: W) -> W:
  Un{I.Not{}, Bin{I.Ugt{}, a, b}}

def W.is_ge(a: W, b: W) -> W:
  Un{I.Not{}, Bin{I.Ult{}, a, b}}

# the same operators by name
def add(a: W, b: W) -> W:
  W.add(a, b)

def sub(a: W, b: W) -> W:
  W.sub(a, b)

def mul(a: W, b: W) -> W:
  W.mul(a, b)

def udiv(a: W, b: W) -> W:
  W.div(a, b)

def umod(a: W, b: W) -> W:
  W.mod(a, b)

def and(a: W, b: W) -> W:
  W.and(a, b)

def or(a: W, b: W) -> W:
  W.or(a, b)

def xor(a: W, b: W) -> W:
  W.xor(a, b)

def eq(a: W, b: W) -> W:
  W.is_eq(a, b)

def ne(a: W, b: W) -> W:
  W.is_ne(a, b)

def lt(a: W, b: W) -> W:
  W.is_lt(a, b)

def gt(a: W, b: W) -> W:
  W.is_gt(a, b)

def le(a: W, b: W) -> W:
  W.is_le(a, b)

def ge(a: W, b: W) -> W:
  W.is_ge(a, b)

def not(a: W) -> W:
  Un{I.Not{}, a}

# two's complement negation
def neg(a: W) -> W:
  Un{I.Neg{}, a}

# 1 bit: is any bit set?
def any(a: W) -> W:
  Un{I.Any{}, a}

# 1 bit: is every bit set?
def all(a: W) -> W:
  Un{I.All{}, a}

# 1 bit: is an odd number of bits set?
def parity(a: W) -> W:
  Un{I.Parity{}, a}

# a + 1, wrapping around
def inc(+a: W) -> W:
  W.add(a, k(width(a), 1n))

# signed comparisons (two's complement)
def slt(a: W, b: W) -> W:
  Bin{I.Slt{}, a, b}

def sgt(a: W, b: W) -> W:
  Bin{I.Sgt{}, a, b}

def sle(a: W, b: W) -> W:
  not(sgt(a, b))

def sge(a: W, b: W) -> W:
  not(slt(a, b))

# shifts by an unsigned amount of any width
def shl(a: W, s: W) -> W:
  Bin{I.Shl{}, a, s}

def shr(a: W, s: W) -> W:
  Bin{I.Shr{}, a, s}

# a shifted right with copies of its sign entering
def sshr(a: W, s: W) -> W:
  Bin{I.Sshr{}, a, s}

# Selection
# ---------

# c ? a : b
def mux(c: W, a: W, b: W) -> W:
  Mux{c, a, b}

# the first value whose condition holds, else d:
# cond([(c1, v1), (c2, v2)], d) is c1 ? v1 : c2 ? v2 : d
def cond(cs: List<&1, W & W>, d: W) -> W:
  match cs:
    case Nil{}:
      d
    case Con{(c, v), t}:
      Mux{c, v, cond(t, d)}

def table.go(+n: Nat, +sel: W, cs: List<&1, Nat & W>, d: W) -> W:
  match cs:
    case Nil{}:
      d
    case Con{(+key, v), t}:
      Mux{W.is_eq(sel, k(n, key)), v, table.go(n, sel, t, d)}

# the value of the first case whose key equals sel, else d (a switch)
def table(+sel: W, cs: List<&1, Nat & W>, d: W) -> W:
  table.go(width(sel), sel, cs, d)

# 1 bit: is any of the 1-bit wires set?
def any_of(ws: List<&2, W>) -> W:
  match ws:
    case Nil{}:
      zero()
    case Con{h, t}:
      match t:
        case Nil{}:
          h
        case Con{_, _}:
          W.or(h, any_of(t))

# 1 bit: are all of the 1-bit wires set?
def all_of(ws: List<&2, W>) -> W:
  match ws:
    case Nil{}:
      one()
    case Con{h, t}:
      match t:
        case Nil{}:
          h
        case Con{_, _}:
          W.and(h, all_of(t))

# Shape
# -----

# {hi, lo}: lo fills the low bits
def cat(hi: W, lo: W) -> W:
  Cat{lo, hi}

# {w1, w2, .., wn}: the last fills the low bits
def cats(ws: List<&2, W>) -> W:
  match ws:
    case Nil{}:
      Lit{0n, 0n}
    case Con{h, t}:
      match t:
        case Nil{}:
          h
        case Con{_, _}:
          Cat{cats(t), h}

# a[lo+len-1 : lo]
def bits(lo: Nat, len: Nat, a: W) -> W:
  Slice{lo, len, a}

# a[i]
def bit(i: Nat, a: W) -> W:
  Slice{i, 1n, a}

# the low n bits of a
def trunc(n: Nat, a: W) -> W:
  Slice{0n, n, a}

# a with k zeros on top
def zext(k: Nat, a: W) -> W:
  Zext{k, a}

# a with k copies of its sign on top
def sext(k: Nat, a: W) -> W:
  Sext{k, a}

# a zero-extended to n bits (a must be at most n bits wide)
def zext_to(n: Nat, +a: W) -> W:
  Zext{Nat.sub(n, width(a)), a}

# a sign-extended to n bits (a must be at most n bits wide)
def sext_to(n: Nat, +a: W) -> W:
  Sext{Nat.sub(n, width(a)), a}

# Memories
# --------

# a memory of 2^abits words of w bits, every word 0 at power-up
type Mem is Data:
  Mem{x: String, w: Nat, abits: Nat}

def mem(x: String, w: Nat, abits: Nat) -> Mem:
  Mem{x, w, abits}

# m[a]: the word at address a (read asynchronously)
def read(m: Mem, a: W) -> W:
  match m:
    case Mem{x, w, _}:
      MRead{x, w, a}

# Designs
# -------

type Decl is Data:
  DIn{x: String, n: Nat}                                  # an input port
  DReg{x: String, n: Nat, init: Nat, next: W}             # a register
  DMem{x: String, w: Nat, abits: Nat, we: W, addr: W, data: W}  # a memory: m[addr] <= data when we
  DOut{x: String, v: W}                                   # an output port

type Design is Data:
  Design{name: String, decls: List<&2, Decl>}

# the input port w (made with input)
def port(w: W) -> Decl:
  match w:
    case In{x, n}:
      DIn{x, n}
    case _:
      DIn{"", 0n}

# the register r (made with reg) starts at init, then becomes v at each
# rising edge
def next(r: W, init: Nat, v: W) -> Decl:
  match r:
    case Reg{x, n}:
      DReg{x, n, init, v}
    case _:
      DReg{"", 0n, init, v}

# a register that holds unless c, then becomes v
def next_when(+r: W, init: Nat, c: W, v: W) -> Decl:
  next(r, init, Mux{c, v, r})

# the memory m: at each rising edge with we set, word a becomes d
def write(m: Mem, we: W, a: W, d: W) -> Decl:
  match m:
    case Mem{x, w, n}:
      DMem{x, w, n, we, a, d}

# the output port x, driven by v
def out(x: String, v: W) -> Decl:
  DOut{x, v}

def design(name: String, ds: List<&2, Decl>) -> Design:
  Design{name, ds}

def Design.decls(d: Design) -> List<&2, Decl>:
  match d:
    case Design{_, ds}:
      ds

def observed.go(ds: List<&2, Decl>) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{DIn{x, _}, t}:
      x <> observed.go(t)
    case Con{DReg{x, _, _, _}, t}:
      x <> observed.go(t)
    case Con{DMem{_, _, _, _, _, _}, t}:
      observed.go(t)
    case Con{DOut{x, _}, t}:
      x <> observed.go(t)

# the signals a cycle of the design shows: its inputs, registers and
# outputs, in the order declared
def observed(d: Design) -> List<&2, String>:
  observed.go(Design.decls(d))

# Equality
# --------

# each operator's number
def Op1.code(op: I.Op1) -> Nat:
  match op:
    case I.Not{}:
      0n
    case I.Neg{}:
      1n
    case I.Any{}:
      2n
    case I.All{}:
      3n
    case I.Parity{}:
      4n

def Op2.code(op: I.Op2) -> Nat:
  match op:
    case I.And{}:
      0n
    case I.Or{}:
      1n
    case I.Xor{}:
      2n
    case I.Add{}:
      3n
    case I.Sub{}:
      4n
    case I.Mul{}:
      5n
    case I.Udiv{}:
      6n
    case I.Umod{}:
      7n
    case I.Eq{}:
      8n
    case I.Ne{}:
      9n
    case I.Ult{}:
      10n
    case I.Ugt{}:
      11n
    case I.Slt{}:
      12n
    case I.Sgt{}:
      13n
    case I.Shl{}:
      14n
    case I.Shr{}:
      15n
    case I.Sshr{}:
      16n

def op1_eq(a: I.Op1, b: I.Op1) -> Bool:
  Nat.is_eq(Op1.code(a), Op1.code(b))

def op2_eq(a: I.Op2, b: I.Op2) -> Bool:
  Nat.is_eq(Op2.code(a), Op2.code(b))

def and3(a: Bool, b: Bool, c: Bool) -> Bool:
  Bool.and(a, Bool.and(b, c))

# a and b are the same wire
def same(a: W, b: W) -> Bool:
  match a b:
    case Lit{n, x} Lit{m, y}:
      Bool.and(Nat.is_eq(n, m), Nat.is_eq(x, y))
    case In{x, n} In{y, m}:
      Bool.and(I.name_eq(x, y), Nat.is_eq(n, m))
    case Reg{x, n} Reg{y, m}:
      Bool.and(I.name_eq(x, y), Nat.is_eq(n, m))
    case Un{o, x} Un{p, y}:
      Bool.and(op1_eq(o, p), same(x, y))
    case Bin{o, x1, x2} Bin{p, y1, y2}:
      and3(op2_eq(o, p), same(x1, y1), same(x2, y2))
    case Mux{x1, x2, x3} Mux{y1, y2, y3}:
      and3(same(x1, y1), same(x2, y2), same(x3, y3))
    case Cat{x1, x2} Cat{y1, y2}:
      Bool.and(same(x1, y1), same(x2, y2))
    case Slice{l1, n1, x} Slice{l2, n2, y}:
      and3(Nat.is_eq(l1, l2), Nat.is_eq(n1, n2), same(x, y))
    case Zext{k, x} Zext{j, y}:
      Bool.and(Nat.is_eq(k, j), same(x, y))
    case Sext{k, x} Sext{j, y}:
      Bool.and(Nat.is_eq(k, j), same(x, y))
    case MRead{m, w, x} MRead{n, v, y}:
      and3(I.name_eq(m, n), Nat.is_eq(w, v), same(x, y))
    case Name{x, a1} Name{y, b1}:
      Bool.and(I.name_eq(x, y), same(a1, b1))
    case _ _:
      False{}

# Lowering to the core
# --------------------

# a comb signal lowering introduces: a name, or a wire Verilog must slice;
# e computes it, src is the wire it computes
type Wire is Data:
  Wire{x: String, n: Nat, e: I.Expr, src: W}

# the wires so far (newest first), a counter for fresh names, and whether
# every name met again was the wire it named first (lower keeps the first;
# the semantics computes each occurrence, so they must agree)
type L is Data:
  L{ws: List<&2, Wire>, k: Nat, ok: Bool}

# a lowered expression, and the state after it
type Lo is Data:
  Lo{e: I.Expr, st: L}

def find_src.if(hit: Bool, src: W, rest: Maybe<&2, W>) -> Maybe<&2, W>:
  match hit:
    case True{}:
      Some{src}
    case False{}:
      rest

def find_src.go(ws: List<&2, Wire>, +x: String) -> Maybe<&2, W>:
  match ws:
    case Nil{}:
      None{}
    case Con{Wire{y, _, _, src}, t}:
      find_src.if(I.name_eq(x, y), src, find_src.go(t, x))

# the wire named x so far, if any
def find_src(st: L, +x: String) -> Maybe<&2, W>:
  match st:
    case L{ws, _, _}:
      find_src.go(ws, x)

def add_wire(w: Wire, st: L) -> L:
  match st:
    case L{ws, k, ok}:
      L{w <> ws, k, ok}

# st, having met a name again as the wire a, whose first wire was src
def again(a: W, src: W, st: L) -> L:
  match st:
    case L{ws, k, ok}:
      L{ws, k, Bool.and(ok, same(a, src))}

type Named is Data:
  Named{x: String, st: L}

def fresh(+n: Nat, e: I.Expr, src: W, st: L) -> Named:
  match st:
    case L{ws, +k, ok}:
      Named{"_t" ++ Nat.show(k), L{Wire{"_t" ++ Nat.show(k), n, e, src} <> ws, 1n+k, ok}}

# the name of a lowered expression (of the wire src): itself when it reads
# a signal, else a fresh wire computing it
def name_of(e: I.Expr, +n: Nat, src: W, st: L) -> Named:
  match e:
    case I.Read{x}:
      Named{x, st}
    case _:
      fresh(n, e, src, st)

def lower.un(op: I.Op1, r: Lo) -> Lo:
  match r:
    case Lo{a, s}:
      Lo{I.Un{op, a}, s}

def lower.bin.go(op: I.Op2, a: I.Expr, r: Lo) -> Lo:
  match r:
    case Lo{b, s}:
      Lo{I.Bin{op, a, b}, s}

def lower.bin(op: I.Op2, r: Lo, kb: L -> Lo) -> Lo:
  match r:
    case Lo{a, s}:
      lower.bin.go(op, a, kb(s))

def lower.mux.b(c: I.Expr, a: I.Expr, r: Lo) -> Lo:
  match r:
    case Lo{b, s}:
      Lo{I.Mux{c, a, b}, s}

def lower.mux.a(c: I.Expr, r: Lo, kb: L -> Lo) -> Lo:
  match r:
    case Lo{a, s}:
      lower.mux.b(c, a, kb(s))

def lower.mux(r: Lo, ka: L -> Lo, kb: L -> Lo) -> Lo:
  match r:
    case Lo{c, s}:
      lower.mux.a(c, ka(s), kb)

def lower.cat.go(lo: I.Expr, r: Lo) -> Lo:
  match r:
    case Lo{hi, s}:
      Lo{I.Cat{lo, hi}, s}

def lower.cat(r: Lo, kh: L -> Lo) -> Lo:
  match r:
    case Lo{lo, s}:
      lower.cat.go(lo, kh(s))

def lower.slice.go(lo: Nat, len: Nat, nm: Named) -> Lo:
  match nm:
    case Named{x, s}:
      Lo{I.Slice{x, lo, len}, s}

def lower.slice(lo: Nat, len: Nat, +n: Nat, src: W, r: Lo) -> Lo:
  match r:
    case Lo{a, s}:
      lower.slice.go(lo, len, name_of(a, n, src, s))

def lower.zext(k: Nat, r: Lo) -> Lo:
  match r:
    case Lo{a, s}:
      Lo{I.Zext{k, a}, s}

def lower.sext.go(k: Nat, n: Nat, nm: Named) -> Lo:
  match nm:
    case Named{x, s}:
      Lo{I.Sext{k, x, n}, s}

def lower.sext(k: Nat, +n: Nat, src: W, r: Lo) -> Lo:
  match r:
    case Lo{a, s}:
      lower.sext.go(k, n, name_of(a, n, src, s))

def lower.mread(m: String, r: Lo) -> Lo:
  match r:
    case Lo{a, s}:
      Lo{I.MRead{m, a}, s}

def lower.name.go(+x: String, n: Nat, a: W, r: Lo) -> Lo:
  match r:
    case Lo{e, s}:
      Lo{I.Read{x}, add_wire(Wire{x, n, e, a}, s)}

def lower.name(m: Maybe<&2, W>, +x: String, n: Nat, +a: W, ka: L -> Lo, st: L) -> Lo:
  match m:
    case Some{src}:
      Lo{I.Read{x}, again(a, src, st)}
    case None{}:
      lower.name.go(x, n, a, ka(st))

# the core expression computing e, with the wires it needs added to st
def lower(e: W, +st: L) -> Lo:
  match e:
    case Lit{n, v}:
      Lo{I.Lit{B.of_nat(n, v)}, st}
    case In{x, _}:
      Lo{I.Read{x}, st}
    case Reg{x, _}:
      Lo{I.Read{x}, st}
    case Un{op, a}:
      lower.un(op, lower(a, st))
    case Bin{op, a, b}:
      lower.bin(op, lower(a, st), s => lower(b, s))
    case Mux{c, a, b}:
      lower.mux(lower(c, st), s => lower(a, s), s => lower(b, s))
    case Cat{lo, hi}:
      lower.cat(lower(lo, st), s => lower(hi, s))
    case Slice{lo, len, +a}:
      lower.slice(lo, len, width(a), a, lower(a, st))
    case Zext{k, a}:
      lower.zext(k, lower(a, st))
    case Sext{k, +a}:
      lower.sext(k, width(a), a, lower(a, st))
    case MRead{m, _, a}:
      lower.mread(m, lower(a, st))
    case Name{+x, +a}:
      lower.name(find_src(st, x), x, width(a), a, s => lower(a, s), st)

# what lowering the declarations builds: the signals of the inputs,
# registers and memories, and of the outputs (each newest first), the comb
# and sync blocks, and the wires
type Acc is Data:
  Acc{sigs: List<&2, I.Sig>, outs: List<&2, I.Sig>, comb: I.Stmt, sync: I.Stmt, st: L}

def decl.in(+x: String, +n: Nat, a: Acc) -> Acc:
  match a:
    case Acc{ss, os, c, y, st}:
      Acc{I.Sig{x, n, B.zeros(n), I.Input{}, False{}} <> ss, os, c, y, st}

def decl.reg(+x: String, +n: Nat, +init: Nat, r: Lo, a: Acc) -> Acc:
  match r a:
    case Lo{e, st} Acc{ss, os, c, y, _}:
      Acc{I.Sig{x, n, B.of_nat(n, init), I.Sync{}, False{}} <> ss, os, c, I.Seq{y, I.Assign{x, e}}, st}

def decl.mem.go(+x: String, +w: Nat, +n: Nat, we: I.Expr, ad: I.Expr, r: Lo, a: Acc) -> Acc:
  match r a:
    case Lo{d, st} Acc{ss, os, c, y, _}:
      Acc{I.Sig{x, w, B.zeros(w), I.Memory{n}, False{}} <> ss, os, c, I.Seq{y, I.If{we, I.MWrite{x, ad, d}, I.Skip{}}}, st}

def decl.mem.a(+x: String, +w: Nat, +n: Nat, we: I.Expr, r: Lo, d: W, a: Acc) -> Acc:
  match r:
    case Lo{ad, st}:
      decl.mem.go(x, w, n, we, ad, lower(d, st), a)

def decl.mem(+x: String, +w: Nat, +n: Nat, r: Lo, ad: W, d: W, a: Acc) -> Acc:
  match r:
    case Lo{we, st}:
      decl.mem.a(x, w, n, we, lower(ad, st), d, a)

def decl.out(+x: String, +n: Nat, r: Lo, a: Acc) -> Acc:
  match r a:
    case Lo{e, st} Acc{ss, os, c, y, _}:
      Acc{ss, I.Sig{x, n, B.zeros(n), I.Comb{}, True{}} <> os, I.Seq{c, I.Assign{x, e}}, y, st}

def Acc.st(a: Acc) -> L:
  match a:
    case Acc{_, _, _, _, st}:
      st

def decl(d: Decl, +a: Acc) -> Acc:
  match d:
    case DIn{x, n}:
      decl.in(x, n, a)
    case DReg{x, n, init, v}:
      decl.reg(x, n, init, lower(v, Acc.st(a)), a)
    case DMem{x, w, n, we, ad, dd}:
      decl.mem(x, w, n, lower(we, Acc.st(a)), ad, dd, a)
    case DOut{x, +v}:
      decl.out(x, width(v), lower(v, Acc.st(a)), a)

def decls(ds: List<&2, Decl>, a: Acc) -> Acc:
  match ds:
    case Nil{}:
      a
    case Con{d, t}:
      decls(t, decl(d, a))

def wire_sigs(ws: List<&2, Wire>, acc: List<&2, I.Sig>) -> List<&2, I.Sig>:
  match ws:
    case Nil{}:
      acc
    case Con{Wire{x, +n, _, _}, t}:
      wire_sigs(t, I.Sig{x, n, B.zeros(n), I.Comb{}, False{}} <> acc)

def wire_stmts(ws: List<&2, Wire>, acc: I.Stmt) -> I.Stmt:
  match ws:
    case Nil{}:
      acc
    case Con{Wire{x, _, e, _}, t}:
      wire_stmts(t, I.Seq{I.Assign{x, e}, acc})

def lower.fin(n: String, a: Acc) -> I.Design:
  match a:
    case Acc{ss, os, c, y, L{+ws, _, _}}:
      I.Design{n, List.append(&2, I.Sig, List.reverse(&2, I.Sig, ss), wire_sigs(ws, List.reverse(&2, I.Sig, os))), wire_stmts(ws, c), y}

# the core design d builds: its inputs, registers and memories in the
# order declared, then the wires (each after the wires it reads), then the
# outputs
def lower_design(d: Design) -> I.Design:
  match d:
    case Design{n, ds}:
      lower.fin(n, decls(ds, Acc{Nil{}, Nil{}, I.Skip{}, I.Skip{}, L{Nil{}, 0n, True{}}}))

def L.ok(st: L) -> Bool:
  match st:
    case L{_, _, ok}:
      ok

# every name of d names one wire: wherever lowering met a name again, it
# was the wire it named first
def names_ok(d: Design) -> Bool:
  L.ok(Acc.st(decls(Design.decls(d), Acc{Nil{}, Nil{}, I.Skip{}, I.Skip{}, L{Nil{}, 0n, True{}}})))

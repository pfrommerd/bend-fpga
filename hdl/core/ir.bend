# hdl/core/ir.bend: the core of the DSL, what the hw front end (hdl/hw)
# lowers to and what the compiler (hdl/compile) translates.
#
# A design is a set of signals and two blocks of statements, as in Amaranth:
# the comb block says what the combinational signals are, and the sync block
# says what the registers become at the next rising edge of the clock.
#
# Expressions are untyped (their values are Bits, hdl/core/bits.bend), but
# the checker (hdl/core/check.bend) accepts only designs where every
# operator's operands have the same width and every assignment's value has
# its signal's width. The front end's operators want operands of one width,
# with explicit Zext and Sext nodes where widths change, so that every
# operator means the same at every width a Verilog context could give it.
#
# Slices and sign extensions read a signal by name: Verilog can select bits
# of a name but not of an expression, so the front end names what it slices.

import Base
import ./bits.bend as B

def word_eq.go(differ: Bool, rest: Unit -> Bool) -> Bool:
  match differ:
    case True{}:
      False{}
    case False{}:
      rest(Unit{})

# Names
# -----

# two words are equal: compared from the low bit, stopping at the first
# difference
def word_eq(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      match a b:
        case WCon{x, at} WCon{y, bt}:
          word_eq.go(Bool.xor(x, y), u => word_eq(p, at, bt))

def char_eq(a: Char, b: Char) -> Bool:
  match a b:
    case Chr{U32{x}} Chr{U32{y}}:
      word_eq(32n, x, y)

# two names are the same string. String.eq, but faster to compute: names
# usually differ in the low bits of their first character
def name_eq(a: String, b: String) -> Bool:
  match a b:
    case SNil{} SNil{}:
      True{}
    case SCon{x, at} SCon{y, bt}:
      Bool.and(char_eq(x, y), name_eq(at, bt))
    case _ _:
      False{}

# Expressions
# -----------

type Op1 is Data:
  Not{}       # ~a        bitwise not
  Neg{}       # -a        two's complement negation
  Any{}       # |a        1 bit: is any bit set?
  All{}       # &a        1 bit: is every bit set?
  Parity{}    # ^a        1 bit: is an odd number of bits set?

type Op2 is Data:
  And{}       # a & b
  Or{}        # a | b
  Xor{}       # a ^ b
  Add{}       # a + b     modulo 2^width
  Sub{}       # a - b     modulo 2^width
  Mul{}       # a * b     modulo 2^width
  Udiv{}      # a / b     unsigned; 0 when b is 0
  Umod{}      # a % b     unsigned; 0 when b is 0
  Eq{}        # a == b    1 bit
  Ne{}        # a != b    1 bit
  Ult{}       # a < b     1 bit, unsigned
  Ugt{}       # a > b     1 bit, unsigned
  Slt{}       # a < b     1 bit, two's complement
  Sgt{}       # a > b     1 bit, two's complement
  Shl{}       # a << b    b unsigned, any width
  Shr{}       # a >> b    zeros enter at the top
  Sshr{}      # a >>> b   copies of the sign enter at the top

type Expr is Data:
  Lit{v: B.Bits}                        # a constant
  Read{x: String}                       # the signal x
  Un{op: Op1, a: Expr}
  Bin{op: Op2, a: Expr, b: Expr}
  Mux{c: Expr, a: Expr, b: Expr}        # c ? a : b (c true when any bit is set)
  Cat{lo: Expr, hi: Expr}               # {hi, lo}
  Slice{x: String, lo: Nat, len: Nat}   # x[lo+len-1 : lo]
  Zext{k: Nat, a: Expr}                 # {k'b0, a}
  Sext{k: Nat, x: String, n: Nat}       # {{k{x[n-1]}}, x}, x being n bits wide
  MRead{m: String, a: Expr}             # m[a]: the word of memory m at address a

# Statements
# ----------

type Stmt is Data:
  Skip{}
  Assign{x: String, e: Expr}            # x.eq(e)
  If{c: Expr, t: Stmt, e: Stmt}         # with m.If(c): t; with m.Else(): e
  Seq{a: Stmt, b: Stmt}                 # a, then b
  MWrite{m: String, a: Expr, d: Expr}   # m[a] <= d (sync only)

# Designs
# -------

# Input: driven from outside; Comb: driven by the comb block, and its init
# when no assignment reaches it; Sync: a register, driven by the sync block;
# Memory: 2^abits words of the signal's width, read asynchronously (MRead)
# and written at the clock edge (MWrite); every word starts at init (0)
type Role is Data:
  Input{}
  Comb{}
  Sync{}
  Memory{abits: Nat}

# a signal: its name, width, initial (reset) value and role; port: an
# output of the design (inputs are always ports)
type Sig is Data:
  Sig{name: String, width: Nat, init: B.Bits, role: Role, port: Bool}

type Design is Data:
  Design{name: String, sigs: List<&2, Sig>, comb: Stmt, sync: Stmt}

# Accessors
# ---------

def Sig.name(s: Sig) -> String:
  match s:
    case Sig{x, _, _, _, _}:
      x

def Sig.width(s: Sig) -> Nat:
  match s:
    case Sig{_, w, _, _, _}:
      w

def Sig.init(s: Sig) -> B.Bits:
  match s:
    case Sig{_, _, v, _, _}:
      v

def Role.is_input(r: Role) -> Bool:
  match r:
    case Input{}:
      True{}
    case _:
      False{}

def Role.is_comb(r: Role) -> Bool:
  match r:
    case Comb{}:
      True{}
    case _:
      False{}

def Role.is_sync(r: Role) -> Bool:
  match r:
    case Sync{}:
      True{}
    case _:
      False{}

def Sig.is_input(s: Sig) -> Bool:
  match s:
    case Sig{_, _, _, r, _}:
      Role.is_input(r)

def Sig.is_comb(s: Sig) -> Bool:
  match s:
    case Sig{_, _, _, r, _}:
      Role.is_comb(r)

def Sig.is_sync(s: Sig) -> Bool:
  match s:
    case Sig{_, _, _, r, _}:
      Role.is_sync(r)

def Design.name(d: Design) -> String:
  match d:
    case Design{n, _, _, _}:
      n

def Design.sigs(d: Design) -> List<&2, Sig>:
  match d:
    case Design{_, ss, _, _}:
      ss

def Design.comb(d: Design) -> Stmt:
  match d:
    case Design{_, _, c, _}:
      c

def Design.sync(d: Design) -> Stmt:
  match d:
    case Design{_, _, _, s}:
      s

def Role.is_memory(r: Role) -> Bool:
  match r:
    case Memory{_}:
      True{}
    case _:
      False{}

def Sig.is_memory(s: Sig) -> Bool:
  match s:
    case Sig{_, _, _, r, _}:
      Role.is_memory(r)

def sigs_where.has(r: Role, +s: Sig) -> Bool:
  match r:
    case Input{}:
      Sig.is_input(s)
    case Comb{}:
      Sig.is_comb(s)
    case Sync{}:
      Sig.is_sync(s)
    case Memory{_}:
      Sig.is_memory(s)

def sigs_where.put(s: Sig, rest: List<&2, Sig>, keep: Bool) -> List<&2, Sig>:
  match keep:
    case True{}:
      s <> rest
    case False{}:
      rest

# the signals with a role
def sigs_where(ss: List<&2, Sig>, +r: Role) -> List<&2, Sig>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, t}:
      sigs_where.put(s, sigs_where(t, r), sigs_where.has(r, s))

def names(ss: List<&2, Sig>) -> List<&2, String>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, t}:
      Sig.name(s) <> names(t)

# does the statement assign x anywhere?
def assigns(+x: String, s: Stmt) -> Bool:
  match s:
    case Skip{}:
      False{}
    case Assign{y, _}:
      name_eq(x, y)
    case If{_, t, e}:
      Bool.or(assigns(x, t), assigns(x, e))
    case Seq{a, b}:
      Bool.or(assigns(x, a), assigns(x, b))
    case MWrite{_, _, _}:
      False{}

def drop_memories.put(m: Bool, s: Sig, rest: List<&2, Sig>) -> List<&2, Sig>:
  match m:
    case True{}:
      rest
    case False{}:
      s <> rest

# the signals that are not memories
def drop_memories(ss: List<&2, Sig>) -> List<&2, Sig>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, t}:
      drop_memories.put(Sig.is_memory(s), s, drop_memories(t))

def keep_memories.put(m: Bool, s: Sig, rest: List<&2, Sig>) -> List<&2, Sig>:
  match m:
    case True{}:
      s <> rest
    case False{}:
      rest

# the memories
def memories(ss: List<&2, Sig>) -> List<&2, Sig>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, t}:
      keep_memories.put(Sig.is_memory(s), s, memories(t))

# the names of a design's signals, its memories left out: what a cycle of
# it shows
def signal_names(d: Design) -> List<&2, String>:
  names(drop_memories(Design.sigs(d)))

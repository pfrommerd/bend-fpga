# hdl/core/check.bend: which core designs the compiler accepts.
#
# Check.ok(d) holds when:
# - every signal has a distinct, legal Verilog name (not "clk", which the
#   compiled module uses for its clock), a width of at least one bit, and an
#   init value of that width; registers are not ports (a compiled port is a
#   wire; drive a comb port from the register)
# - every expression is well typed: the operands of each operator have the
#   same width, a slice stays inside its signal (hdl/core/ir.bend)
# - the comb block assigns only comb signals, the sync block only registers,
#   each with a value of the signal's width; only the sync block writes
#   memories, each once at most (a memory has one write port), and a
#   memory is only read through MRead, at an address of its address width
# - a memory has at least one address bit and starts at 0, and is no port
# - each comb signal depends only on inputs, registers and comb signals
#   declared before it: there are no comb loops
#
# hdl/hw/check.bend's ok adds the front end's own condition (each name
# names one wire); Check.ok is what the compiler's laws assume, and a
# design's proof shows ok by {==}.

import Base
import ./bits.bend as B
import ./ir.bend as I

# Lookups
# -------

def find.if(found: Bool, s: I.Sig, rest: Maybe<&2, I.Sig>) -> Maybe<&2, I.Sig>:
  match found:
    case True{}:
      Some{s}
    case False{}:
      rest

# the signal named x
def find(ss: List<&2, I.Sig>, +x: String) -> Maybe<&2, I.Sig>:
  match ss:
    case Nil{}:
      None{}
    case Con{+s, t}:
      find.if(I.name_eq(x, I.Sig.name(s)), s, find(t, x))

def width_of.sig(r: I.Role, w: Nat) -> Maybe<&2, Nat>:
  match r:
    case I.Memory{_}:
      None{}
    case _:
      Some{w}

# a signal's width (a memory is not a value: it is read through MRead)
def width_of.go(m: Maybe<&2, I.Sig>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{I.Sig{_, w, _, r, _}}:
      width_of.sig(r, w)

def same.if(ok: Bool, x: Nat) -> Maybe<&2, Nat>:
  match ok:
    case True{}:
      Some{x}
    case False{}:
      None{}

# Widths
# ------

def positive(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

def is_width(m: Maybe<&2, Nat>, +n: Nat) -> Bool:
  match m:
    case Some{x}:
      Bool.and(positive(n), Nat.is_eq(x, n))
    case None{}:
      False{}

# memory m's word width, when a, its address, is abits wide
def mread_width(m: Maybe<&2, I.Sig>, a: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case Some{I.Sig{_, w, _, I.Memory{n}, _}}:
      same.if(is_width(a, n), w)
    case _:
      None{}

def width_of(+ss: List<&2, I.Sig>, +x: String) -> Maybe<&2, Nat>:
  width_of.go(find(ss, x))

def role_of.go(m: Maybe<&2, I.Sig>) -> Maybe<&2, I.Role>:
  match m:
    case None{}:
      None{}
    case Some{I.Sig{_, _, _, r, _}}:
      Some{r}

def has(xs: List<&2, String>, +x: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, t}:
      Bool.or(I.name_eq(x, y), has(t, x))

def all_in(xs: List<&2, String>, +ys: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(has(ys, x), all_in(t, ys))

# both widths, when equal and positive
def same(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match a b:
    case Some{+x} Some{y}:
      same.if(Bool.and(positive(x), Nat.is_eq(x, y)), x)
    case _ _:
      None{}

def nonzero(a: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match a:
    case Some{+x}:
      same.if(positive(x), x)
    case None{}:
      None{}

def plus(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match a b:
    case Some{x} Some{y}:
      Some{Nat.add(x, y)}
    case _ _:
      None{}

# r when a is a positive width
def then(a: Maybe<&2, Nat>, r: Nat) -> Maybe<&2, Nat>:
  match a:
    case Some{x}:
      same.if(positive(x), r)
    case None{}:
      None{}

def op1_width(op: I.Op1, a: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match op:
    case I.Not{}:
      nonzero(a)
    case I.Neg{}:
      nonzero(a)
    case _:
      then(a, 1n)

# a shift has its left operand's width; its count is any positive width
def shift_width(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match a b:
    case Some{+x} Some{y}:
      same.if(Bool.and(positive(x), positive(y)), x)
    case _ _:
      None{}

def op2_width(op: I.Op2, +a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match op:
    case I.Eq{}:
      then(same(a, b), 1n)
    case I.Ne{}:
      then(same(a, b), 1n)
    case I.Ult{}:
      then(same(a, b), 1n)
    case I.Slt{}:
      then(same(a, b), 1n)
    case I.Ugt{}:
      then(same(a, b), 1n)
    case I.Sgt{}:
      then(same(a, b), 1n)
    case I.Shl{}:
      shift_width(a, b)
    case I.Shr{}:
      shift_width(a, b)
    case I.Sshr{}:
      shift_width(a, b)
    case _:
      same(a, b)

# a slice of len bits from lo stays inside an n-bit signal
def slice_width(n: Maybe<&2, Nat>, +lo: Nat, +len: Nat) -> Maybe<&2, Nat>:
  match n:
    case Some{x}:
      same.if(Bool.and(positive(len), Nat.is_le(Nat.add(lo, len), x)), len)
    case None{}:
      None{}

# x is n bits wide (n positive); the extension is n + k bits
def sext_width(m: Maybe<&2, Nat>, +n: Nat, k: Nat) -> Maybe<&2, Nat>:
  match m:
    case Some{x}:
      same.if(Bool.and(positive(n), Nat.is_eq(x, n)), Nat.add(n, k))
    case None{}:
      None{}

def mux_width(c: Maybe<&2, Nat>, ab: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match c ab:
    case Some{x} Some{+y}:
      same.if(positive(x), y)
    case _ _:
      None{}

# the width of e, when e is well typed
def width(+ss: List<&2, I.Sig>, e: I.Expr) -> Maybe<&2, Nat>:
  match e:
    case I.Lit{v}:
      nonzero(Some{B.width(v)})
    case I.Read{x}:
      width_of(ss, x)
    case I.Un{op, a}:
      op1_width(op, width(ss, a))
    case I.Bin{op, a, b}:
      op2_width(op, width(ss, a), width(ss, b))
    case I.Mux{c, a, b}:
      mux_width(width(ss, c), same(width(ss, a), width(ss, b)))
    case I.Cat{lo, hi}:
      plus(nonzero(width(ss, lo)), nonzero(width(ss, hi)))
    case I.Slice{x, lo, len}:
      slice_width(width_of(ss, x), lo, len)
    case I.Zext{k, a}:
      plus(nonzero(width(ss, a)), Some{k})
    case I.Sext{k, x, n}:
      sext_width(width_of(ss, x), n, k)
    case I.MRead{m, a}:
      mread_width(find(ss, m), width(ss, a))

def is_some_width(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case Some{x}:
      positive(x)
    case None{}:
      False{}

def assign_ok(m: Maybe<&2, I.Sig>, +r: I.Role, w: Maybe<&2, Nat>) -> Bool:
  match m:
    case Some{+s}:
      Bool.and(I.sigs_where.has(r, s), is_width(w, I.Sig.width(s)))
    case None{}:
      False{}

# a write to memory m: its address abits wide, its data a word
def mwrite_ok(m: Maybe<&2, I.Sig>, a: Maybe<&2, Nat>, d: Maybe<&2, Nat>) -> Bool:
  match m:
    case Some{I.Sig{_, +w, _, I.Memory{+n}, _}}:
      Bool.and(is_width(a, n), is_width(d, w))
    case _:
      False{}

# every assignment in s is to a signal with role r, of the signal's width,
# and every condition is well typed
def stmt_ok(s: I.Stmt, +ss: List<&2, I.Sig>, +r: I.Role) -> Bool:
  match s:
    case I.Skip{}:
      True{}
    case I.Assign{x, e}:
      assign_ok(find(ss, x), r, width(ss, e))
    case I.If{c, t, e}:
      Bool.and(is_some_width(width(ss, c)), Bool.and(stmt_ok(t, ss, r), stmt_ok(e, ss, r)))
    case I.Seq{a, b}:
      Bool.and(stmt_ok(a, ss, r), stmt_ok(b, ss, r))
    case I.MWrite{m, a, d}:
      Bool.and(I.Role.is_sync(r), mwrite_ok(find(ss, m), width(ss, a), width(ss, d)))

def writes.one(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# how many writes to memory m s makes
def writes(s: I.Stmt, +m: String) -> Nat:
  match s:
    case I.MWrite{y, _, _}:
      writes.one(I.name_eq(m, y))
    case I.If{_, t, e}:
      Nat.add(writes(t, m), writes(e, m))
    case I.Seq{a, b}:
      Nat.add(writes(a, m), writes(b, m))
    case _:
      0n

# each memory is written once in the sync block at most (it has one port)
def one_write(ms: List<&2, String>, +sync: I.Stmt) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{m, t}:
      Bool.and(Nat.is_le(writes(sync, m), 1n), one_write(t, sync))

# Dependencies
# ------------

# the signals e reads
def reads(e: I.Expr) -> List<&2, String>:
  match e:
    case I.Lit{_}:
      Nil{}
    case I.Read{x}:
      [x]
    case I.Un{_, a}:
      reads(a)
    case I.Bin{_, a, b}:
      List.append(&2, String, reads(a), reads(b))
    case I.Mux{c, a, b}:
      List.append(&2, String, reads(c), List.append(&2, String, reads(a), reads(b)))
    case I.Cat{lo, hi}:
      List.append(&2, String, reads(lo), reads(hi))
    case I.Slice{x, _, _}:
      [x]
    case I.Zext{_, a}:
      reads(a)
    case I.Sext{_, x, _}:
      [x]
    case I.MRead{m, a}:
      m <> reads(a)

def deps.if(hit: Bool, ds: List<&2, String>) -> List<&2, String>:
  match hit:
    case True{}:
      ds
    case False{}:
      Nil{}

# the signals x's value depends on through s: what its assignments read,
# and the conditions over them
def deps(s: I.Stmt, +x: String) -> List<&2, String>:
  match s:
    case I.Skip{}:
      Nil{}
    case I.Assign{y, e}:
      deps.if(I.name_eq(x, y), reads(e))
    case I.If{c, +t, +e}:
      deps.if(Bool.or(I.assigns(x, t), I.assigns(x, e)), List.append(&2, String, reads(c), List.append(&2, String, deps(t, x), deps(e, x))))
    case I.Seq{a, b}:
      List.append(&2, String, deps(a, x), deps(b, x))
    case I.MWrite{_, _, _}:
      Nil{}

# a comb signal's dependencies are all known
def order.here(is_comb: Bool, +x: String, +comb: I.Stmt, +known: List<&2, String>) -> Bool:
  match is_comb:
    case True{}:
      all_in(deps(comb, x), known)
    case False{}:
      True{}

def order.add(is_comb: Bool, x: String, known: List<&2, String>) -> List<&2, String>:
  match is_comb:
    case True{}:
      x <> known
    case False{}:
      known

# each comb signal depends only on known signals: the inputs, the registers
# and the comb signals declared before it
def order_ok(ss: List<&2, I.Sig>, +comb: I.Stmt, +known: List<&2, String>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{I.Sig{+x, _, _, r, _}, t}:
      +c = I.Role.is_comb(r)
      Bool.and(order.here(c, x, comb, known), order_ok(t, comb, order.add(c, x, known)))

# the Verilog keywords a signal name may not be (IEEE 1364-2005 Annex B),
# and clk, the compiled module's clock
def keywords() -> List<&2, String>:
  ["always", "and", "assign", "automatic", "begin", "buf", "bufif0",
   "bufif1", "case", "casex", "casez", "cell", "cmos", "config", "deassign",
   "default", "defparam", "design", "disable", "edge", "else", "end",
   "endcase", "endconfig", "endfunction", "endgenerate", "endmodule",
   "endprimitive", "endspecify", "endtable", "endtask", "event", "for",
   "force", "forever", "fork", "function", "generate", "genvar", "highz0",
   "highz1", "if", "ifnone", "incdir", "include", "initial", "inout",
   "input", "instance", "integer", "join", "large", "liblist", "library",
   "localparam", "macromodule", "medium", "module", "nand", "negedge",
   "nmos", "nor", "noshowcancelled", "not", "notif0", "notif1", "or",
   "output", "parameter", "pmos", "posedge", "primitive", "pull0", "pull1",
   "pulldown", "pullup", "pulsestyle_ondetect", "pulsestyle_onevent",
   "rcmos", "real", "realtime", "reg", "release", "repeat", "rnmos", "rpmos",
   "rtran", "rtranif0", "rtranif1", "scalared", "showcancelled", "signed",
   "small", "specify", "specparam", "strong0", "strong1", "supply0",
   "supply1", "table", "task", "time", "tran", "tranif0", "tranif1", "tri",
   "tri0", "tri1", "triand", "trior", "trireg", "unsigned", "use", "uwire",
   "vectored", "wait", "wand", "weak0", "weak1", "while", "wire", "wor",
   "xnor", "xor", "clk"]

# Declarations
# ------------

def code(c: Char) -> Nat:
  match c:
    case Chr{u}:
      U32.to_nat(u)

def in_range(+n: Nat, lo: Nat, hi: Nat) -> Bool:
  Bool.and(Nat.is_le(lo, n), Nat.is_le(n, hi))

def is_head.go(+n: Nat) -> Bool:
  Bool.or(Bool.or(in_range(n, 65n, 90n), in_range(n, 97n, 122n)), Nat.is_eq(n, 95n))

def is_tail.go(+n: Nat) -> Bool:
  Bool.or(is_head.go(n), in_range(n, 48n, 57n))

def tail_ok(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{c, t}:
      Bool.and(is_tail.go(code(c)), tail_ok(t))

def name_ok.go(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{c, t}:
      Bool.and(is_head.go(code(c)), tail_ok(t))

# a simple Verilog identifier, not a keyword, and not "clk"
def name_ok(+s: String) -> Bool:
  Bool.and(name_ok.go(s), Bool.not(has(keywords(), s)))

def port_ok(r: I.Role, p: Bool) -> Bool:
  match r:
    case I.Sync{}:
      Bool.not(p)
    case I.Memory{_}:
      Bool.not(p)
    case _:
      True{}

# a memory has at least one address bit, and starts at 0
def mem_ok(r: I.Role, v: B.Bits) -> Bool:
  match r:
    case I.Memory{n}:
      Bool.and(positive(n), B.is_zero(v))
    case _:
      True{}

def sig_ok(s: I.Sig, +seen: List<&2, String>) -> Bool:
  match s:
    case I.Sig{+x, +w, +v, +r, p}:
      Bool.and(Bool.and(name_ok(x), Bool.not(has(seen, x))), Bool.and(Bool.and(positive(w), Nat.is_eq(B.width(v), w)), Bool.and(port_ok(r, p), mem_ok(r, v))))

def sigs_ok(ss: List<&2, I.Sig>, +seen: List<&2, String>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{+s, t}:
      Bool.and(sig_ok(s, seen), sigs_ok(t, I.Sig.name(s) <> seen))

# Designs
# -------

# the compiler accepts d
def ok(d: I.Design) -> Bool:
  match d:
    case I.Design{n, +ss, +comb, +sync}:
      Bool.and(Bool.and(name_ok(n), sigs_ok(ss, Nil{})),
        Bool.and(Bool.and(stmt_ok(comb, ss, I.Comb{}), stmt_ok(sync, ss, I.Sync{})),
          Bool.and(order_ok(ss, comb, I.names(List.append(&2, I.Sig, I.sigs_where(ss, I.Input{}), List.append(&2, I.Sig, I.sigs_where(ss, I.Sync{}), I.memories(ss))))),
            one_write(I.names(I.memories(ss)), sync))))

# Statements
# ----------

def role_is(m: Maybe<&2, I.Sig>, r: I.Role) -> Bool:
  match m:
    case Some{s}:
      I.sigs_where.has(r, s)
    case None{}:
      False{}

# a letter or _
def is_head(c: Char) -> Bool:
  is_head.go(code(c))

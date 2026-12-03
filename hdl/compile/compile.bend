# hdl/compile/compile.bend: core designs to Verilog.
#
# A design compiles to one module, clocked by its input clk:
#
#   module <name>(input wire clk, input wire [w-1:0] <each input>,
#                 output wire [w-1:0] <each comb port>);
#     wire [w-1:0] <each other comb signal>;
#     reg  [w-1:0] <each register> = <its init>;
#     assign <comb signal> = <its driver>;
#     always @(posedge clk) <register> <= <its driver>;
#   endmodule
#
# A signal's driver is one expression: what its block leaves in it
# (drive_correct, hdl/LAWS.bend). The If statements of a block become
# conditional operators, and a comb signal no assignment reaches is its init,
# a register its own value.
#
# Each core expression becomes one Verilog expression, operator for
# operator. Check.ok makes every operand as wide as its operator, so
# Verilog's context-dependent widths (IEEE 1364-2005 5.4) never widen an
# operand. The two signed operators are wrapped so their sign never leaks
# into the expression around them: a < b is $signed(a) < $signed(b) (a
# comparison's result is unsigned), and a >>> b is
# $unsigned($signed(a) >>> b) (a system function's argument is
# self-determined, 5.5.1). Division and remainder by 0 give 0, as in the
# DSL, through a guard.

import Base
import ../core/bits.bend as B
import ../core/ir.bend as I
import ../verilog/ast.bend as A

# Drivers
# -------

def drive.assign(is_x: Bool, e: I.Expr, d: I.Expr) -> I.Expr:
  match is_x:
    case True{}:
      e
    case False{}:
      d

def drive.if(hit: Bool, c: I.Expr, t: I.Expr, e: I.Expr, d: I.Expr) -> I.Expr:
  match hit:
    case True{}:
      I.Mux{c, t, e}
    case False{}:
      d

# what the block s leaves in x, as one expression, x being d before it
def drive(s: I.Stmt, +x: String, +d: I.Expr) -> I.Expr:
  match s:
    case I.Skip{}:
      d
    case I.Assign{y, e}:
      drive.assign(I.name_eq(x, y), e, d)
    case I.If{c, +t, +e}:
      drive.if(Bool.or(I.assigns(x, t), I.assigns(x, e)), c, drive(t, x, d), drive(e, x, d), d)
    case I.Seq{a, b}:
      drive(b, x, drive(a, x, d))
    case I.MWrite{_, _, _}:
      d

# Expressions
# -----------

def num(n: Nat) -> A.Expr:
  A.VNum{None{}, A.RDec{}, n}

# the literal n'b<v>
def lit(+v: B.Bits) -> A.Expr:
  A.VNum{Some{B.width(v)}, A.RBin{}, B.to_nat(v)}

def list(es: List<&2, A.Expr>) -> A.Expr:
  match es:
    case Nil{}:
      A.VNil{}
    case Con{h, t}:
      A.VCon{h, list(t)}

def call(f: String, e: A.Expr) -> A.Expr:
  A.VSys{f, A.VCon{e, A.VNil{}}}

def op1(op: I.Op1) -> A.UOp:
  match op:
    case I.Not{}:
      A.UNot{}
    case I.Neg{}:
      A.UNeg{}
    case I.Any{}:
      A.UROr{}
    case I.All{}:
      A.URAnd{}
    case I.Parity{}:
      A.URXor{}

def bin(o: A.BOp, a: A.Expr, b: A.Expr) -> A.Expr:
  A.VBin{o, a, b}

# a / b and a % b, 0 when b is 0 (Verilog leaves them x): (|b) ? (a / b) :
# (a ^ a), a ^ a being 0 at the width of the context
def guard(o: A.BOp, +a: A.Expr, +b: A.Expr) -> A.Expr:
  A.VCond{A.VUn{A.UROr{}, b}, bin(o, a, b), bin(A.BXor{}, a, a)}

def op2(op: I.Op2, +a: A.Expr, +b: A.Expr) -> A.Expr:
  match op:
    case I.And{}:
      bin(A.BAnd{}, a, b)
    case I.Or{}:
      bin(A.BOr{}, a, b)
    case I.Xor{}:
      bin(A.BXor{}, a, b)
    case I.Add{}:
      bin(A.BAdd{}, a, b)
    case I.Sub{}:
      bin(A.BSub{}, a, b)
    case I.Mul{}:
      bin(A.BMul{}, a, b)
    case I.Udiv{}:
      guard(A.BDiv{}, a, b)
    case I.Umod{}:
      guard(A.BMod{}, a, b)
    case I.Eq{}:
      bin(A.BEq{}, a, b)
    case I.Ne{}:
      bin(A.BNe{}, a, b)
    case I.Ult{}:
      bin(A.BLt{}, a, b)
    case I.Ugt{}:
      bin(A.BGt{}, a, b)
    case I.Slt{}:
      bin(A.BLt{}, call("signed", a), call("signed", b))
    case I.Sgt{}:
      bin(A.BGt{}, call("signed", a), call("signed", b))
    case I.Shl{}:
      bin(A.BShl{}, a, b)
    case I.Shr{}:
      bin(A.BShr{}, a, b)
    case I.Sshr{}:
      call("unsigned", bin(A.BSshr{}, call("signed", a), b))

# {k'b0, a}; a itself when k is 0
def zext(k: Nat, a: A.Expr) -> A.Expr:
  match k:
    case 0n:
      a
    case 1n+p:
      A.VCat{list([A.VNum{Some{1n+p}, A.RBin{}, 0n}, a])}

# {{k{x[n-1]}}, x}; x itself when k is 0
def sext(k: Nat, +x: String, n: Nat) -> A.Expr:
  match k:
    case 0n:
      A.VId{x}
    case 1n+p:
      A.VCat{list([A.VRep{num(1n+p), list([A.VIdx{A.VId{x}, num(Nat.sub(n, 1n))}])}, A.VId{x}])}

# the Verilog expression computing e
def expr(e: I.Expr) -> A.Expr:
  match e:
    case I.Lit{v}:
      lit(v)
    case I.Read{x}:
      A.VId{x}
    case I.Un{op, a}:
      A.VUn{op1(op), expr(a)}
    case I.Bin{op, a, b}:
      op2(op, expr(a), expr(b))
    case I.Mux{c, a, b}:
      A.VCond{expr(c), expr(a), expr(b)}
    case I.Cat{lo, hi}:
      A.VCat{list([expr(hi), expr(lo)])}
    case I.Slice{x, +lo, len}:
      A.VSli{A.VId{x}, num(Nat.sub(Nat.add(lo, len), 1n)), num(lo)}
    case I.Zext{k, a}:
      zext(k, expr(a))
    case I.Sext{k, x, n}:
      sext(k, x, n)
    case I.MRead{m, a}:
      A.VIdx{A.VId{m}, expr(a)}

# Memories
# --------

# every word of memory x (w bits wide) set to 0, from word k on, n words:
# the statements of its initial block
def zero_words(n: Nat, +x: String, +w: Nat, +k: Nat) -> A.Stmt:
  match n:
    case 0n:
      A.TNil{}
    case 1n+p:
      A.TCon{A.TSet{A.VIdx{A.VId{x}, num(k)}, lit(B.zeros(w))}, zero_words(p, x, w, 1n+k)}

# the address and data of a memory write
type Port is Data:
  Port{a: I.Expr, d: I.Expr}

def port_of.first(a: Maybe<&2, Port>, b: Maybe<&2, Port>) -> Maybe<&2, Port>:
  match a:
    case Some{p}:
      Some{p}
    case None{}:
      b

def port_of.write(hit: Bool, a: I.Expr, d: I.Expr) -> Maybe<&2, Port>:
  match hit:
    case True{}:
      Some{Port{a, d}}
    case False{}:
      None{}

# the write to memory m in s (Check.ok allows one at most)
def port_of(s: I.Stmt, +m: String) -> Maybe<&2, Port>:
  match s:
    case I.MWrite{y, a, d}:
      port_of.write(I.name_eq(m, y), a, d)
    case I.If{_, t, e}:
      port_of.first(port_of(t, m), port_of(e, m))
    case I.Seq{a, b}:
      port_of.first(port_of(a, m), port_of(b, m))
    case _:
      None{}

def bit(b: Bool) -> I.Expr:
  I.Lit{B.bit(b)}

def writes.if(hit: Bool, c: I.Expr, t: I.Expr, e: I.Expr) -> I.Expr:
  match hit:
    case True{}:
      I.Mux{c, t, e}
    case False{}:
      bit(False{})

def port_of.some(a: Maybe<&2, Port>, b: Maybe<&2, Port>) -> Bool:
  match a b:
    case None{} None{}:
      False{}
    case _ _:
      True{}

# whether s writes memory m, given the values of the cycle: 1 bit
def wen(s: I.Stmt, +m: String) -> I.Expr:
  match s:
    case I.MWrite{y, _, _}:
      bit(I.name_eq(m, y))
    case I.If{c, +t, +e}:
      writes.if(port_of.some(port_of(t, m), port_of(e, m)), c, wen(t, m), wen(e, m))
    case I.Seq{a, b}:
      I.Bin{I.Or{}, wen(a, m), wen(b, m)}
    case _:
      bit(False{})

# always @(posedge clk) if (<wen>) x[<a>] <= <d>; nothing if x is never
# written
def write_port(p: Maybe<&2, Port>, +x: String, +sync: I.Stmt) -> List<&2, A.Item>:
  match p:
    case None{}:
      Nil{}
    case Some{Port{a, d}}:
      [A.IAlways{[A.SPos{"clk"}], A.TIf{expr(wen(sync, x)), A.TSetNb{A.VIdx{A.VId{x}, expr(a)}, expr(d)}, A.TSkip{}}}]

# Modules
# -------

# [w-1:0]; nothing for one bit
def range(w: Nat) -> Maybe<&2, A.Range>:
  match w:
    case 0n:
      None{}
    case 1n+p:
      match p:
        case 0n:
          None{}
        case 1n+q:
          Some{A.Range{num(1n+q), num(0n)}}

def port.out(p: Bool, x: String, w: Nat) -> List<&2, A.Port>:
  match p:
    case True{}:
      [A.Port{A.DOut{}, A.NWire{}, range(w), [x]}]
    case False{}:
      Nil{}

def port.of(r: I.Role, p: Bool, x: String, w: Nat) -> List<&2, A.Port>:
  match r:
    case I.Input{}:
      [A.Port{A.DIn{}, A.NWire{}, range(w), [x]}]
    case I.Comb{}:
      port.out(p, x, w)
    case I.Sync{}:
      Nil{}
    case I.Memory{_}:
      Nil{}

# the module's ports: clk, the inputs, the comb ports
def ports(ss: List<&2, I.Sig>) -> List<&2, A.Port>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{I.Sig{x, w, _, r, p}, t}:
      List.append(&2, A.Port, port.of(r, p, x, w), ports(t))

def items(xs: List<&2, A.Item>, rest: A.Item) -> A.Item:
  match xs:
    case Nil{}:
      rest
    case Con{h, t}:
      A.ICon{h, items(t, rest)}

def decl.wire(p: Bool, x: String, w: Nat) -> List<&2, A.Item>:
  match p:
    case True{}:
      Nil{}
    case False{}:
      [A.INet{A.NWire{}, False{}, range(w), [A.Decl{x, None{}}]}]

def decl.of(r: I.Role, p: Bool, +x: String, +w: Nat, v: B.Bits) -> List<&2, A.Item>:
  match r:
    case I.Input{}:
      Nil{}
    case I.Comb{}:
      decl.wire(p, x, w)
    case I.Sync{}:
      [A.INet{A.NReg{}, False{}, range(w), [A.Decl{x, Some{lit(v)}}]}]
    case I.Memory{+n}:
      [A.IMem{False{}, range(w), x, num(0n), num(Nat.sub(Nat.pow(2n, n), 1n))}, A.IInitial{A.TBlock{zero_words(Nat.pow(2n, n), x, w, 0n)}}]

# the declarations: a wire for each comb signal that is not a port, a reg
# (at its init value) for each register
def decls(ss: List<&2, I.Sig>, rest: A.Item) -> A.Item:
  match ss:
    case Nil{}:
      rest
    case Con{I.Sig{x, w, v, r, p}, t}:
      items(decl.of(r, p, x, w, v), decls(t, rest))

def logic.of(r: I.Role, +x: String, v: B.Bits, +comb: I.Stmt, +sync: I.Stmt) -> List<&2, A.Item>:
  match r:
    case I.Input{}:
      Nil{}
    case I.Comb{}:
      [A.IAssign{None{}, A.VId{x}, expr(drive(comb, x, I.Lit{v}))}]
    case I.Sync{}:
      [A.IAlways{[A.SPos{"clk"}], A.TSetNb{A.VId{x}, expr(drive(sync, x, I.Read{x}))}}]
    case I.Memory{_}:
      write_port(port_of(sync, x), x, sync)

# the logic: assign each comb signal its driver, and update each register
# to its driver at each rising edge of clk
def logic(ss: List<&2, I.Sig>, +comb: I.Stmt, +sync: I.Stmt) -> A.Item:
  match ss:
    case Nil{}:
      A.INil{}
    case Con{I.Sig{x, _, v, r, _}, t}:
      items(logic.of(r, x, v, comb, sync), logic(t, comb, sync))

# the module a design compiles to
def module(d: I.Design) -> A.Module:
  match d:
    case I.Design{n, +ss, comb, sync}:
      A.Module{n, Nil{}, A.Port{A.DIn{}, A.NWire{}, None{}, ["clk"]} <> ports(ss), decls(ss, logic(ss, comb, sync))}

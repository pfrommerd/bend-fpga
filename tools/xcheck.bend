# tools/xcheck.bend: prints a design's compiled Verilog, a testbench that
# drives it with pseudo-random inputs and prints every signal each cycle,
# and (as //E comment lines) what the core semantics of the lowered design
# says each cycle prints.
# tools/xcheck.sh runs the testbench in iverilog and compares: a check of
# the simulator hdl/sim against an independent Verilog implementation.
#
#   bend tools/xcheck.bend -o build/xcheck && build/xcheck <design> <seed>

import Base
import ../hdl/core/bits.bend as B
import ../hdl/sim/logic.bend as G
import ../hdl/core/ir.bend as I
import ../hdl/core/sem.bend as S
import ../hdl/compile/compile.bend as Co
import ../hdl/hw/hw.bend as H
import ../hdl/verilog/ast.bend as A
import ../hdl/verilog/print.bend as Pr
import ./simcheck.bend as T
import ./designs.bend as Ds

def bin(v: B.Bits) -> String:
  T.show_vec(G.of_bits(v))

def decl.go(r: I.Role, p: Bool, x: String, w: Nat) -> String:
  match r p:
    case I.Input{} _:
      "  reg [" ++ Nat.show(Nat.sub(w, 1n)) ++ ":0] " ++ x ++ " = 0;\n"
    case I.Comb{} True{}:
      "  wire [" ++ Nat.show(Nat.sub(w, 1n)) ++ ":0] " ++ x ++ ";\n"
    case _ _:
      ""

def decl(s: I.Sig) -> String:
  match s:
    case I.Sig{x, w, _, r, p}:
      decl.go(r, p, x, w)

def conn.go(r: I.Role, p: Bool, +x: String) -> String:
  match r p:
    case I.Input{} _:
      ", ." ++ x ++ "(" ++ x ++ ")"
    case I.Comb{} True{}:
      ", ." ++ x ++ "(" ++ x ++ ")"
    case _ _:
      ""

def conn(s: I.Sig) -> String:
  match s:
    case I.Sig{x, _, _, r, p}:
      conn.go(r, p, x)

def each(~f: I.Sig -> String, ss: List<&2, I.Sig>) -> String:
  match ss:
    case Nil{}:
      ""
    case Con{s, t}:
      f(s) ++ each(~f, t)

def fmt(ss: List<&2, I.Sig>) -> String:
  match ss:
    case Nil{}:
      ""
    case Con{_, t}:
      " %b" ++ fmt(t)

def args(ss: List<&2, I.Sig>) -> String:
  match ss:
    case Nil{}:
      ""
    case Con{s, t}:
      ", dut." ++ I.Sig.name(s) ++ args(t)

def drive(env: S.Env) -> String:
  match env:
    case S.ENil{}:
      ""
    case S.ECon{x, +v, rest}:
      "    " ++ x ++ " = " ++ Nat.show(B.width(v)) ++ "'b" ++ bin(v) ++ ";\n" ++ drive(rest)
    case S.EMem{_, _, _, _, rest}:
      drive(rest)

def cycles(ins: List<&2, S.Env>, +ss: List<&2, I.Sig>) -> String:
  match ins:
    case Nil{}:
      ""
    case Con{i, t}:
      "    clk = 0;\n" ++ drive(i) ++ "    #1 $display(\"" ++ fmt(ss) ++ "\"" ++ args(ss) ++ ");\n    clk = 1; #1;\n" ++ cycles(t, ss)

def expect.env(e: S.Env) -> String:
  match e:
    case S.ENil{}:
      ""
    case S.ECon{_, v, rest}:
      " " ++ bin(v) ++ expect.env(rest)
    case S.EMem{_, _, _, _, rest}:
      expect.env(rest)

def expect(es: List<&2, S.Env>) -> String:
  match es:
    case Nil{}:
      ""
    case Con{e, t}:
      "//E" ++ expect.env(e) ++ "\n" ++ expect(t)

def bench(+hd: H.Design, +seed: Nat) -> String:
  +d = H.lower_design(hd)
  +ss = I.drop_memories(I.Design.sigs(d))
  +ins = T.inputs(40n, H.Design.decls(hd), seed)
  "module tb;\n  reg clk = 0;\n" ++ each(~decl, ss) ++ "  " ++ I.Design.name(d) ++ " dut(.clk(clk)" ++ each(~conn, ss) ++ ");\n  initial begin\n    #1;\n" ++ cycles(ins, ss) ++ "    $finish;\n  end\nendmodule\n" ++ expect(S.trace(d, ins))

def run(+d: H.Design, +seed: Nat) -> IO(Unit):
  do IO<Unit>:
    IO.print(Pr.render(Pr.design(A.Design{[Co.module(H.lower_design(d))]})))
    IO.print(bench(d, seed))

def main.go(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{n, Con{s, _}}}:
      run(Ds.find(n), Ds.seed(s))
    case _:
      IO.print("usage: xcheck <design> <seed>")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    main.go(args)

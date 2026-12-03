# tools/export.bend: prints a design's compiled Verilog.
#
#   bend tools/export.bend -o build/export && build/export <design>
#
# The lowered design must pass the core checker (hdl/core/check.bend); a
# design that does not is refused. (hdl/hw/check.bend's names_ok, which
# relates the lowered design to the hw semantics, is the laws' concern: it
# is exponential on designs that share wires deeply, such as lc4_lab3.)

import Base
import ../hdl/hw/hw.bend as H
import ../hdl/core/check.bend as C
import ../hdl/compile/compile.bend as Co
import ../hdl/verilog/ast.bend as A
import ../hdl/verilog/print.bend as Pr
import ./designs.bend as Ds

def emit(ok: Bool, +d: H.Design, +n: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("// GENERATED from the design " ++ n ++ " (tools/designs.bend); do not edit.\n`timescale 1ns / 1ps\n`default_nettype none\n\n" ++ Pr.render(Pr.design(A.Design{[Co.module(H.lower_design(d))]})))
    case False{}:
      IO.die(Unit, 1, "the design " ++ n ++ " does not pass the core checker")

def main.go(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+n, _}}:
      emit(C.ok(H.lower_design(Ds.find(n))), Ds.find(n), n)
    case _:
      IO.print("usage: export <design>")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    main.go(args)

# testbeds/lc4/single/design.bend: a single-cycle LC4 processor, in the hw
# DSL.
#
# One instruction per cycle (per cycle with gwe high): the PC fetches the
# instruction from the memory outside (combinational, as in the CIS 371
# labs), the datapath computes its writes, and the edge commits them.
# State: the PC (0x8200 at power-up and reset), the NZP bits, and the
# register file, a memory of eight 16-bit words. The compiled module is a
# drop-in lc4_processor for the lab testbench.

import Base
import ../../../hdl/hw/hw.bend as H
import ../datapath.bend as P

def rst() -> H.W:
  H.input("rst", 1n)

def gwe() -> H.W:
  H.input("gwe", 1n)

def insn() -> H.W:
  H.input("i_cur_insn", 16n)

def ld() -> H.W:
  H.input("i_cur_dmem_data", 16n)

def sw() -> H.W:
  H.input("switch_data", 8n)

def pc() -> H.W:
  H.reg("pc", 16n)

def nzp() -> H.W:
  H.reg("nzp", 3n)

def rf() -> H.Mem:
  H.mem("rf", 16n, 3n)

# what the instruction at the PC computes
def out() -> P.Out:
  P.datapath(P.In{pc(), nzp(), rf(), insn(), ld()})

def design() -> H.Design:
  H.design("lc4_processor", List.concat(&2, H.Decl, [
    [H.port(rst()), H.port(gwe()), H.port(insn()), H.port(ld()), H.port(sw())],
    P.commit(rst(), gwe(), H.one(), pc(), nzp(), rf(), out()),
    P.outputs(pc(), insn(), ld(), sw(), H.k(2n, 0n), H.one(), out())]))

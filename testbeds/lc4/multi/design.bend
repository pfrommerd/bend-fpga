# testbeds/lc4/multi/design.bend: a multi-cycle LC4 processor, in the hw
# DSL.
#
# Two cycles per instruction (per two cycles with gwe high). FETCH latches
# the instruction the bench drives (the word at the PC) into the
# instruction register and changes nothing else; EXECUTE runs the datapath
# (testbeds/lc4/datapath.bend) on the instruction register and commits its
# writes. The instruction memory is read only in FETCH, as with a real
# fetch stage; the testbench sees FETCH as a stall cycle (test_stall 2).
# State: the PC (0x8200 at power-up and reset), the NZP bits, the register
# file, the phase (exec: 0 in FETCH, 1 in EXECUTE; 0 at power-up and reset)
# and the instruction register.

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

def exec() -> H.W:
  H.reg("exec", 1n)

def ir() -> H.W:
  H.reg("ir", 16n)

def rf() -> H.Mem:
  H.mem("rf", 16n, 3n)

# what the instruction register's instruction computes
def out() -> P.Out:
  P.datapath(P.In{pc(), nzp(), rf(), ir(), ld()})

def design() -> H.Design:
  H.design("lc4_processor", List.concat(&2, H.Decl, [
    [H.port(rst()), H.port(gwe()), H.port(insn()), H.port(ld()), H.port(sw())],
    P.commit(rst(), gwe(), exec(), pc(), nzp(), rf(), out()),
    [H.next(exec(), 0n, H.mux(gwe(), H.mux(rst(), H.zero(), H.not(exec())), exec())),
     H.next(ir(), 0n, H.mux(H.all_of([gwe(), H.not(rst()), H.not(exec())]), insn(), ir()))],
    P.outputs(pc(), ir(), ld(), sw(), H.mux(exec(), H.k(2n, 0n), H.k(2n, 2n)), exec(), out())]))

# testbeds/regfile/design.bend: a register file (a memory of eight 8-bit
# words, one write port, two read ports) feeding an accumulator: the
# smallest design that exercises memories through the whole flow.

import Base
import ../../hdl/hw/hw.bend as H

def we() -> H.W:
  H.input("we", 1n)

def waddr() -> H.W:
  H.input("waddr", 3n)

def wdata() -> H.W:
  H.input("wdata", 8n)

def ra() -> H.W:
  H.input("ra", 3n)

def rb() -> H.W:
  H.input("rb", 3n)

def rf() -> H.Mem:
  H.mem("rf", 8n, 3n)

def acc() -> H.W:
  H.reg("acc", 8n)

# the word at ra
def qa() -> H.W:
  H.name("a", H.read(rf(), ra()))

def qb() -> H.W:
  H.read(rf(), rb())

def design() -> H.Design:
  H.design("regfile", [
    H.port(we()),
    H.port(waddr()),
    H.port(wdata()),
    H.port(ra()),
    H.port(rb()),
    H.write(rf(), we(), waddr(), (wdata() + acc() : H.W)),
    H.next(acc(), 0n, (acc() .^. (qa() + qb() : H.W) : H.W)),
    H.out("qa", qa()),
    H.out("qb", qb()),
    H.out("hi", H.bits(4n, 4n, qa()))])

# testbeds/counter/design.bend: a counter with enable and synchronous clear,
# the smallest design that exercises the whole flow (hw DSL, lowering,
# compile, Sim).

import Base
import ../../hdl/hw/hw.bend as H

def en() -> H.W:
  H.input("en", 1n)

def clr() -> H.W:
  H.input("clr", 1n)

def count() -> H.W:
  H.reg("count", 4n)

# 0 on clr, else one more on en (wrapping from 15 to 0), else the same
def next() -> H.W:
  H.cond([(clr(), H.k(4n, 0n)), (en(), H.inc(count()))], count())

def design() -> H.Design:
  H.design("counter", [
    H.port(en()),
    H.port(clr()),
    H.next(count(), 0n, next()),
    H.out("q", count()),
    H.out("wrap", H.eq(count(), H.k(4n, 15n)))])

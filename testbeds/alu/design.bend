# testbeds/alu/design.bend: every operator of the core, on 8-bit operands,
# with registers fed back so that values evolve. Its point is to exercise
# the widths and signedness Verilog gives each operator (the signed
# comparison and shift above all), so the simulator and iverilog are
# checked on all of them.

import Base
import ../../hdl/hw/hw.bend as H

def a() -> H.W:
  H.input("a", 8n)

def b() -> H.W:
  H.input("b", 8n)

def op() -> H.W:
  H.input("op", 4n)

def acc() -> H.W:
  H.reg("acc", 8n)

def flags() -> H.W:
  H.reg("flags", 4n)

# a + acc, one bit wider
def sum() -> H.W:
  H.name("sum", (H.zext(1n, a()) + H.zext(1n, acc()) : H.W))

# a * b, as wide as both
def wide() -> H.W:
  H.name("wide", (H.zext(8n, a()) * H.zext(8n, b()) : H.W))

# the operation op selects
def res() -> H.W:
  H.name("res", H.table(op(), [
    (0n, (a() + b() : H.W)),
    (1n, (a() - acc() : H.W)),
    (2n, (a() * b() : H.W)),
    (3n, (a() .&. H.not(b()) : H.W)),
    (4n, H.xor(H.or(a(), b()), acc())),
    (5n, H.shl(a(), H.bits(0n, 3n, b()))),
    (6n, H.shr(a(), H.bits(0n, 3n, b()))),
    (7n, H.sshr(a(), H.bits(0n, 3n, b()))),
    (8n, H.neg(acc())),
    (9n, H.bits(1n, 8n, sum())),
    (10n, H.cat(H.bits(0n, 4n, b()), H.bits(4n, 4n, a()))),
    (11n, H.sext(4n, flags())),
    (12n, H.mux(b(), a(), acc()))
  ], H.zext(4n, flags())))

def design() -> H.Design:
  H.design("alu", [
    H.port(a()),
    H.port(b()),
    H.port(op()),
    H.next(acc(), 5n, H.cond([(H.eq(a(), b()), H.k(8n, 1n)), (H.sgt(acc(), b()), (acc() + res() : H.W))], acc())),
    H.next(flags(), 0n, H.cats([H.parity(H.bits(4n, 8n, wide())), H.any(res()), H.lt(a(), b()), H.slt(a(), b())])),
    H.out("out", res()),
    H.out("hi", H.bits(8n, 8n, wide())),
    H.out("all", H.all(acc())),
    H.out("ge", H.ge(acc(), a()))])

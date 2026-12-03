# tools/designs.bend: the testbed designs the tools know, by name.

import Base
import ../hdl/hw/hw.bend as H
import ../testbeds/counter/design.bend as Counter
import ../testbeds/alu/design.bend as Alu
import ../testbeds/regfile/design.bend as Regfile
import ../testbeds/lc4/single/design.bend as Lc4Single
import ../testbeds/lc4/multi/design.bend as Lc4Multi
import ../testbeds/lc4/lab3/design.bend as Lc4Lab3

type Entry is Data:
  Entry{key: String, d: H.Design}

def all() -> List<&2, Entry>:
  [Entry{"counter", Counter.design()}, Entry{"alu", Alu.design()}, Entry{"regfile", Regfile.design()},
   Entry{"lc4_single", Lc4Single.design()}, Entry{"lc4_multi", Lc4Multi.design()},
   Entry{"lc4_lab3", Lc4Lab3.design()}]

def find.if(hit: Bool, d: H.Design, rest: Maybe<&2, H.Design>) -> Maybe<&2, H.Design>:
  match hit:
    case True{}:
      Some{d}
    case False{}:
      rest

def find.go(es: List<&2, Entry>, +k: String) -> Maybe<&2, H.Design>:
  match es:
    case Nil{}:
      None{}
    case Con{Entry{n, d}, t}:
      find.if(String.eq(k, n), d, find.go(t, k))

def find.or(m: Maybe<&2, H.Design>) -> H.Design:
  match m:
    case Some{d}:
      d
    case None{}:
      Counter.design()

# the design named k (the counter when k names none)
def find(+k: String) -> H.Design:
  find.or(find.go(all(), k))

def seed.go(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}:
      n
    case None{}:
      1n

def seed(s: String) -> Nat:
  seed.go(Nat.read(s))

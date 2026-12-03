# hdl/hw/check.bend: which hw designs the compiler accepts.
#
# ok(d) holds when:
# - every name names one wire (hw.bend's names_ok, which lowering checks:
#   lower keeps the first wire it meets under a name, while the semantics
#   computes every occurrence, so they must be the same wire)
# - every input, register and memory a wire reads is declared, at the
#   width it is read at (the semantics reads an input from the bench and a
#   register from the registers; the core reads whatever signal has the
#   name)
# - the lowered design passes the core checker (hdl/core/check.bend:
#   widths agree, names are legal and distinct, no comb loops, one write
#   per memory)
#
# hdl/OPEN.bend's laws assume ok; a design's proof shows it by {==}, and
# the tools refuse a design without it. Both checks walk a design's wires
# as trees, so they take time exponential in how deeply wires are shared:
# lc4_lab3's divider is out of reach.

import Base
import ../core/ir.bend as I
import ../core/check.bend as C
import ./hw.bend as H

# Leaves
# ------

def has_in(ds: List<&2, H.Decl>, +x: String, +n: Nat) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{H.DIn{y, m}, t}:
      Bool.or(Bool.and(I.name_eq(x, y), Nat.is_eq(n, m)), has_in(t, x, n))
    case Con{_, t}:
      has_in(t, x, n)

def has_reg(ds: List<&2, H.Decl>, +x: String, +n: Nat) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{H.DReg{y, m, _, _}, t}:
      Bool.or(Bool.and(I.name_eq(x, y), Nat.is_eq(n, m)), has_reg(t, x, n))
    case Con{_, t}:
      has_reg(t, x, n)

def has_mem(ds: List<&2, H.Decl>, +x: String, +w: Nat) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{H.DMem{y, v, _, _, _, _}, t}:
      Bool.or(Bool.and(I.name_eq(x, y), Nat.is_eq(w, v)), has_mem(t, x, w))
    case Con{_, t}:
      has_mem(t, x, w)

def and3(a: Bool, b: Bool, c: Bool) -> Bool:
  Bool.and(a, Bool.and(b, c))

# every input, register and memory e reads is declared in ds, at its width
def leaves(e: H.W, +ds: List<&2, H.Decl>) -> Bool:
  match e:
    case H.Lit{_, _}:
      True{}
    case H.In{x, n}:
      has_in(ds, x, n)
    case H.Reg{x, n}:
      has_reg(ds, x, n)
    case H.Un{_, a}:
      leaves(a, ds)
    case H.Bin{_, a, b}:
      Bool.and(leaves(a, ds), leaves(b, ds))
    case H.Mux{c, a, b}:
      and3(leaves(c, ds), leaves(a, ds), leaves(b, ds))
    case H.Cat{lo, hi}:
      Bool.and(leaves(lo, ds), leaves(hi, ds))
    case H.Slice{_, _, a}:
      leaves(a, ds)
    case H.Zext{_, a}:
      leaves(a, ds)
    case H.Sext{_, a}:
      leaves(a, ds)
    case H.MRead{m, w, a}:
      Bool.and(has_mem(ds, m, w), leaves(a, ds))
    case H.Name{_, a}:
      leaves(a, ds)

def decl_leaves(d: H.Decl, +ds: List<&2, H.Decl>) -> Bool:
  match d:
    case H.DIn{_, _}:
      True{}
    case H.DReg{_, _, _, v}:
      leaves(v, ds)
    case H.DMem{_, _, _, we, a, dd}:
      and3(leaves(we, ds), leaves(a, ds), leaves(dd, ds))
    case H.DOut{_, v}:
      leaves(v, ds)

def decls_leaves(xs: List<&2, H.Decl>, +ds: List<&2, H.Decl>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{d, t}:
      Bool.and(decl_leaves(d, ds), decls_leaves(t, ds))

# every input, register and memory d reads is declared, at its width
def leaves_ok(d: H.Design) -> Bool:
  match d:
    case H.Design{_, +ds}:
      decls_leaves(ds, ds)

# Designs
# -------

# the compiler accepts d
def ok(+d: H.Design) -> Bool:
  and3(H.names_ok(d), leaves_ok(d), C.ok(H.lower_design(d)))

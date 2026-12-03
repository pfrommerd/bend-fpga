# LAWS.bend: what bend-fpga claims. Each import states its laws; PROOF.bend
# proves them all (`bend PROOF.bend` is the gate). Claims still open are in
# the OPEN.bend files (`make open` lists them).
#
# - hdl/LAWS.bend                  the compiler: each signal's driver
#                                  computes what its block of statements
#                                  leaves in it
# - testbeds/counter/LAWS.bend     the counter, compiled and simulated as
#                                  IEEE Verilog, implements its spec (given
#                                  hw_compiled, hdl/OPEN.bend)
# - testbeds/lc4/isa/LAWS.bend     the LC4 spec: decode inverts encode, and
#                                  the privilege bit PSR[15] is unobservable
# - testbeds/lc4/single/LAWS.bend  the single-cycle LC4 processor in the hw
#                                  DSL, compiled and simulated, implements
#                                  LC4 (given hw_compiled)
# - testbeds/lc4/multi/LAWS.bend   the multi-cycle LC4 processor, compiled
#                                  and simulated, implements LC4 as a
#                                  processor that fetches (given
#                                  hw_compiled)

import Base
import ./hdl/LAWS.bend as Hdl
import ./testbeds/counter/LAWS.bend as Counter
import ./testbeds/lc4/isa/LAWS.bend as Lc4
import ./testbeds/lc4/single/LAWS.bend as Lc4Single
import ./testbeds/lc4/multi/LAWS.bend as Lc4Multi

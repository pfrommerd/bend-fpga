# bend-fpga: provable hardware in Bend.
#
#   make check      check every law and proof (the gate)
#   make traces     run the LC4 spec against the PennSim traces
#   make roundtrip  parse and reprint every exported LC4 processor (and
#                   Nbit_reg): the same AST?
#   make sim        simulate the exported LC4 processors in iverilog against
#                   the CIS 371 testbench and the PennSim traces
#   make verilog    export every LC4 processor to build/testbed_<name>.v
#   make simcheck   run the testbed designs three ways, the hw semantics, the
#                   core semantics of the lowered design, and the compiled
#                   Verilog in the Bend IEEE simulator (hdl/sim), under
#                   several schedules: do they agree?
#   make xcheck     the same designs in iverilog against the core semantics:
#                   does an independent simulator agree with hdl/sim?
#   make open       list the laws still open (the OPEN.bend files)
#   make all        all of the above

BEND   := bend
PROGS  := testbeds/lc4/tests/programs
TESTS  := test_alu test_br test_mem test_ld_br test_all house wireframe
LC4    := lc4_single lc4_multi lc4_lab3

HDL    := $(shell find hdl tools testbeds -name "*.bend")
DESIGNS := counter alu regfile lc4_single lc4_multi lc4_lab3

.PHONY: all check traces roundtrip sim verilog simcheck xcheck open clean
.SECONDARY:

all: check simcheck xcheck traces roundtrip verilog sim

check:
	$(BEND) PROOF.bend

build/simcheck: $(HDL)
	@mkdir -p build
	$(BEND) tools/simcheck.bend -o $@

simcheck: build/simcheck
	./build/simcheck

build/xcheck/xcheck: $(HDL)
	@mkdir -p build/xcheck
	$(BEND) tools/xcheck.bend -o $@

xcheck: build/xcheck/xcheck
	tools/xcheck.sh $(DESIGNS)

build/export: $(HDL)
	@mkdir -p build
	$(BEND) tools/export.bend -o $@

build/testbed_%.v: build/export
	./build/export $* > $@


open:
	@for f in $$(find . -name OPEN.bend -not -path "./build/*"); do printf "%-32s " $$f; $(BEND) $$f 2>&1 | grep -o "[0-9]* TODOs* found" || echo "none open"; done

build/lc4_trace: testbeds/lc4/isa/*.bend hdl/*.bend
	@mkdir -p build
	$(BEND) testbeds/lc4/isa/trace.bend -o $@

traces: build/lc4_trace
	@for t in $(TESTS); do printf '%-12s ' $$t; ./build/lc4_trace $(PROGS)/$$t.hex $(PROGS)/$$t.ctrace; done

build/vtool: tools/vtool.bend hdl/verilog/*.bend
	@mkdir -p build
	$(BEND) tools/vtool.bend -o $@

roundtrip: build/vtool verilog
	@for f in $(foreach c,$(LC4),build/testbed_$(c).v) testbeds/lc4/tests/tb/include/register.v; do printf "%-36s " $$f; ./build/vtool roundtrip $$f; done

verilog: $(foreach c,$(LC4),build/testbed_$(c).v)

sim: verilog
	@for c in $(LC4); do for t in $(TESTS); do printf '%-12s %-12s ' $$c $$t; \
	  IVFLAGS=-g2005 tools/simlab.sh testbed_$$c $$t build/testbed_$$c.v | tail -1 | sed 's/ \[.*//'; done; done

clean:
	rm -rf build

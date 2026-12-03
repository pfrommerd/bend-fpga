#!/bin/sh
# Runs the CIS 371 LC4 testbench (iverilog) on a processor.
#
#   tools/simlab.sh <name> <test> <src.v>...
#
# <test> names a program in testbeds/lc4/tests/programs (test_alu, house, ...): its
# memory image and its PennSim trace. The sources define lc4_processor;
# Nbit_reg and the memory come from tests/lc4/tb/include.
set -e
here="$(cd "$(dirname "$0")/.." && pwd)"
tb="$here/testbeds/lc4/tests/tb"
progs="$here/testbeds/lc4/tests/programs"
name="$1"; test="$2"; shift 2
dir="$here/build/sim/$name/$test"
rm -rf "$dir"; mkdir -p "$dir/inc"  # bram.v includes ../.set_testcase.v from an include dir
cat > "$dir/.set_testcase.v" <<EOF
\`define INPUT_FILE "$progs/$test.ctrace"
\`define MEMORY_IMAGE_FILE "$progs/$test.hex"
EOF
srcs=""
for f in "$@"; do srcs="$srcs $(cd "$(dirname "$f")" && pwd)/$(basename "$f")"; done
cd "$dir"
inc="$tb/include"
iverilog $IVFLAGS -I "$tb" -I "$inc" -I "$dir/inc" -DNDEBUG -o sim -s test_processor "$tb/testbench_lc4_processor.v" $srcs \
  "$inc/register.v" "$inc/lc4_memory.v" "$inc/clock_util.v" "$inc/delay_eight_cycles.v" "$inc/bram.v"
vvp -n sim | grep -E 'Simulation finished|Error at line' | head -5

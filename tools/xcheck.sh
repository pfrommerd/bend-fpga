#!/bin/sh
# Checks the Bend simulator's reading of compiled designs against iverilog:
# for each design and seed, runs tools/xcheck.bend's testbench in iverilog
# and compares every signal, every cycle, with the DSL semantics (which
# tools/simcheck.bend compares with hdl/sim).
#
#   tools/xcheck.sh [design ...]
set -e
here="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$here/build/xcheck"
bin="$here/build/xcheck/xcheck"
[ "$bin" -nt "$here/tools/xcheck.bend" ] || bend "$here/tools/xcheck.bend" -o "$bin"
designs="${*:-counter}"
fail=0
for d in $designs; do
  for seed in 1 2 3; do
    out="$here/build/xcheck/$d-$seed"
    "$bin" "$d" "$seed" > "$out.v"
    grep '^//E' "$out.v" | sed 's#^//E ##' > "$out.want"
    iverilog -g2005 -o "$out.vvp" "$out.v"
    vvp -n "$out.vvp" | grep -v '^\$finish\|VCD\|finish called' | sed 's/^ //' > "$out.got"
    if cmp -s "$out.want" "$out.got"; then
      echo "$d seed $seed: iverilog agrees ($(wc -l < "$out.got") cycles)"
    else
      echo "$d seed $seed: DIFFER"; diff "$out.want" "$out.got" | head -5; fail=1
    fi
  done
done
exit $fail

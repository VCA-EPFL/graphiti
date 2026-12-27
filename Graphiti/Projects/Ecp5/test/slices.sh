#!/bin/bash
# slices.sh [COUNT] [SEED]: proves with Yosys that slices with random settings are equal to its models of the parts.
# (TRELLIS_COMB is not used: in Yosys 0.72 its carry output has no driver.)
# YOSYS: the program to use.
here=$(dirname "$(realpath "$0")"); n=${1:-40}; Y=${YOSYS:-yowasp-yosys}; d=$(mktemp -d); trap 'rm -r "$d"' EXIT
(cd "$here/../../../.." && lake env lean --run "$here/slices.lean" "$n" "${2:-1}") > "$d/s.v" || { cat "$d/s.v"; exit 1; }
cd "$d" || exit 1
{ echo "read_verilog -lib +/lattice/cells_sim_ecp5.v; read_verilog +/lattice/cells_sim_ecp5.v; read_verilog s.v"
  for ((i = 0; i < n; i++)); do
    echo "hierarchy -check; design -save all; hierarchy -top gold$i; proc; flatten; opt_clean; rename gold$i g; design -stash G"
    echo "design -load all; hierarchy -top mine$i; proc; flatten; opt_clean; rename mine$i m; design -stash M"
    echo "design -reset; design -copy-from G -as g g; design -copy-from M -as m m; async2sync; miter -equiv -make_assert -flatten g m x; hierarchy -top x; sat -verify -tempinduct -prove-asserts -set-def-inputs -seq 0 x; design -load all"
  done; } > run.ys
$Y -q run.ys > log 2>&1; s=$?
if [ $s = 0 ]; then echo "$n slices are equal to the models of Yosys"; else tail -20 log; echo "NOT EQUAL"; exit 1; fi

#!/bin/bash
# chip.sh [CELLS]
#   The whole chip (../Dual/OnFpga.lean), with its memories inside: 40 programs through its pins, then again with devices that are ready at random,
#   then its clock for several placements.  CELLS is the mapped core.
#   YOSYS, NEXTPNR: the programs to use.  OUT: where to put the files.  SEEDS: the placements.  JOBS: how many at a time.
export LC_ALL=C
here=$(dirname "$(realpath "$0")"); cells=$(realpath "${1:-$here/../mapped/fast.cells}"); Y=${YOSYS:-yowasp-yosys}; jobs=${JOBS:-4}
export NEXTPNR=${NEXTPNR:-yowasp-nextpnr-ecp5}; D=${OUT:-$(mktemp -d)}/chip; mkdir -p "$D/programs"; cd "$here" || exit 1
(cd ../../../../../.. && lake env lean --run "$here/chip.lean" "$cells" "$here/programs/crc.bin" "$D/chip.json") || exit 1
python3 programs.py "$D/programs" 32 4K || exit 1
cp dp16kd.v "$D"; cd "$D" || exit 1
RT=${CXXRTL:-$(find "$(dirname "$(realpath "$(command -v "$Y")")")/.." -path '*cxxrtl/runtime' -type d | head -1)}
$Y -q -p "read_json chip.json; read_verilog -overwrite +/lattice/cells_sim_ecp5.v; read_verilog -overwrite dp16kd.v; hierarchy -top rv32i_chip; proc; flatten; clean; write_cxxrtl -g0 model.cc" > yosys.log 2>&1 || { grep ERROR yosys.log; exit 1; }
g++ -std=c++17 -I"$RT" -DCORE="\"$D/model.cc\"" "$here/chip.cc" -o run -Os -fno-tree-vrp -fno-gcse || exit 1  # about 10 minutes
bad=0; [ "$(./run fast - | cut -d' ' -f3)" = "$(awk '$1 == "crc" {print $2}' programs/results.txt)" ] || { echo "the memories of the file: wrong"; bad=1; }
for mode in fast slow; do
  printf '%s\n' programs/*.bin | xargs -P "$jobs" -n 1 timeout 900 ./run $mode | sort > $mode.txt
  join <(sort programs/results.txt) $mode.txt | awk -v m=$mode '{ok=($2==$4); g+=ok; if(!ok) b=b" "$1} END {print m": "g+0" right of 40, "(b?"wrong:"b:"none wrong"); exit g!=40}' || bad=1
done
seeds=${SEEDS:-$(echo {1..8})}
printf '%s\n' $seeds | xargs -P "$jobs" -I{} sh -c '$NEXTPNR --85k --speed 8 --seed {} --freq 150 --lpf-allow-unconstrained --timing-allow-fail --placer-heap-critexp 4 --placer-heap-timingweight 30 --json chip.json --textcfg {}.config --write {}.json > place{}.log 2>&1'
for s in $seeds; do grep 'Max frequency' place$s.log | tail -1 | grep -o '[0-9.]* MHz (' | cut -d' ' -f1; done | sort -n |
  awk '{f[NR]=$1; printf "%s ",$1} END {k=int((NR+1)/2); printf "\nmedian of %d: %.1f MHz\n",NR,NR%2?f[k]:(f[k]+f[k+1])/2}'
exit $bad

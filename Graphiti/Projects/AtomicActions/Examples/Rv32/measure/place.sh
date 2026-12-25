#!/bin/bash
# place.sh CORE.v|PLACE.json
#   The clock that the core reaches with its memories on an ECP5 (LFE5U-85, speed 8), for several placements.
#   PLACE.json is the place.json of map.sh.  A Verilog file goes through the mapper of Yosys only.
#   YOSYS, NEXTPNR: the programs to use.  OUT: where to put the files.  SEEDS: the placements.  JOBS: how many at a time.
export LC_ALL=C
here=$(dirname "$(realpath "$0")"); core=$(realpath "$1"); Y=${YOSYS:-yowasp-yosys}; export NEXTPNR=${NEXTPNR:-yowasp-nextpnr-ecp5}
seeds=${SEEDS:-$(echo {1..24})}; D=${OUT:-$(mktemp -d)}/$(basename "${core%.*}"); mkdir -p "$D"; cd "$D" || exit 1
case $core in
*.json) cp "$core" place.json;;
*) cp "$core" core.v; cp "$here"/{slices,soc}.v .  # some builds of Yosys only see this folder
  $Y -q -p "read_verilog core.v; hierarchy -top top; proc; flatten; opt; memory_collect; memory_libmap -lib +/lattice/lutrams_trellis.txt -no-auto-block; techmap -map +/lattice/lutrams_map_trellis.v; opt; read_verilog -DAW=10 soc.v; hierarchy -top soc; synth_lattice -family ecp5 -top soc -run begin:map_luts; techmap -map +/lattice/latches_map.v; abc9 -W 300; clean; synth_lattice -family ecp5 -top soc -run map_cells:edif; write_json place.json" > place.log 2>&1 || { grep ERROR place.log; exit 1; };;
esac
printf '%s\n' $seeds | xargs -P "${JOBS:-8}" -I{} sh -c 'timeout 600 $NEXTPNR --85k --speed 8 --seed {} --freq 150 --lpf-allow-unconstrained --timing-allow-fail --placer-heap-critexp 4 --placer-heap-timingweight 30 --json place.json > place{}.log 2>&1'
f=$(for s in $seeds; do grep 'Max frequency' place$s.log | tail -1 | grep -o '[0-9.]* MHz (' | cut -d' ' -f1; done | sort -n)
awk '{f[NR]=$1; printf "%s ",$1} END {k=int((NR+1)/2); printf "\nmedian of %d: %.1f MHz\n",NR,NR%2?f[k]:(f[k]+f[k+1])/2}' <<< "$f"
grep -hE 'Total (LUT4|DFF)s' place${seeds%% *}.log | sed 's/^Info: *//'

#!/bin/bash
# map.sh DESIGN
#   Maps a proved netlist to the ECP5: DESIGN is pipeline, dual or fast (see export.lean).  The files, in OUT:
#   netlist.json (the proved netlist, for test.sh), DESIGN.cells (the parts), DESIGN.proof (the data of the proof that the parts do the same, for
#   ../mapped; not for dual), gates.json (the parts again, for test.sh) and place.json (with the memories of soc.v, for place.sh).
#   YOSYS: the program to use.  OUT: where to put the files, by default a new temporary folder.  CELLS: only make gates.json and place.json, from these parts.
set -e; here=$(dirname "$(realpath "$0")"); Y=${YOSYS:-yowasp-yosys}; D=${OUT:-$(mktemp -d)}; mkdir -p "$D"; D=$(realpath "$D"); ecp5=$here/../../../Ecp5
run() { (cd "$here/../../../../../.."; lake env lean --run "$@"); }
[ -z "$CELLS" ] || cp "$CELLS" "$D/$1.cells"
cd "$D"; cp "$here"/{boxes,soc}.v .
if [ -z "$CELLS" ]; then
  run "$here/export.lean" "$1" "$D"
  python3 - << 'END'
import json
j = json.load(open('netlist.json')); (m,) = j['modules'].values(); j['modules'] = {'top': m}  # soc.v calls it top
m['netnames'].update({f'N_{n}_{i}': dict(hide_name=0, bits=[n + i], attributes={}) for n, w in json.load(open('hints.json'))['words'] for i in range(w)})
json.dump(j, open('named.json', 'w'))
END
  # a register without a first value gets 0, as in the proved netlist when its first value is open
  $Y -q -p "read_json named.json; setundef -init -zero; opt_merge; opt_clean; write_json merged.json"
  python3 "$here/slices.py" merged.json slices.json hints.json
  $Y -q -p "read_verilog -lib -specify boxes.v; read_json slices.json; hierarchy -top top; proc; flatten; opt; memory_collect; memory_libmap -lib +/lattice/lutrams_trellis.txt -no-auto-block; techmap -map +/lattice/lutrams_map_trellis.v; opt; synth_lattice -family ecp5 -top top -run begin:map_luts; techmap -map +/lattice/latches_map.v; abc9 -W $([ "$1" = pipeline ] && echo 300 || echo 700); techmap -map boxes.v -D UNBOX; clean; synth_lattice -family ecp5 -top top -noiopad -run map_cells:edif; select -assert-none t:SLICE_LUT t:HARD_LUT; write_json raw.json" > gates.log 2>&1 || { grep ERROR gates.log; exit 1; }
  python3 "$here/legal.py" raw.json legal.json
  python3 "$ecp5/cells.py" legal.json "$1.cells" "$1.names"
  [ "$1" = dual ] || { run "$ecp5/question.lean" "$1" "$D/$1.cells" > "$1.question"; python3 "$ecp5/find.py" "$1.question" "$1.names" "$1.proof" | tail -2; }
fi
run "$here/mapped.lean" "$D/$1.cells" "$D/gates.json"
# soc.v around an empty box, then the parts in the box
one=$(python3 - << 'END'
import json
(m,) = json.load(open('gates.json'))['modules'].values()
open('box.v', 'w').write('(* blackbox *) module top(' + ', '.join(f"{x['direction']} [{len(x['bits']) - 1}:0] {n}" for n, x in m['ports'].items()) + '); endmodule\n')
print('-DONE' if len(m['ports']['ibus_resp_data']['bits']) == 32 else '')  # a core that fetches one word at a time
END
)
$Y -q -p "read_verilog box.v; read_verilog -DAW=10 $one soc.v; synth_lattice -family ecp5 -top soc -abc9; write_json soc.json" > soc.log 2>&1 || { grep ERROR soc.log; exit 1; }
python3 "$here/join.py" gates.json soc.json place.json
echo "$D"

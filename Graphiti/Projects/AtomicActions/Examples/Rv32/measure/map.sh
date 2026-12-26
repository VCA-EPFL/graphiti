#!/bin/bash
# map.sh DESIGN
#   Maps a proved netlist to the ECP5: DESIGN is pipeline, dual or fast (see export.lean).  The files, in OUT:
#   netlist.json (the proved netlist, for test.sh; hints.json has names and hints for it), gates.json (the core after the mapper, for test.sh) and
#   place.json (with the memories of soc.v, for place.sh).
#   YOSYS: the program to use.  OUT: where to put the files, by default a new temporary folder.
set -e; here=$(dirname "$(realpath "$0")"); Y=${YOSYS:-yowasp-yosys}; D=${OUT:-$(mktemp -d)}; mkdir -p "$D"; D=$(realpath "$D")
(cd "$here/../../../../../.."; lake env lean --run "$here/export.lean" "$1" "$D")
cd "$D"; cp "$here"/{boxes,soc}.v .
python3 - << 'END'
import json
j = json.load(open('netlist.json')); (m,) = j['modules'].values(); j['modules'] = {'top': m}  # soc.v calls it top
m['netnames'].update({f'N_{n}_{i}': dict(hide_name=0, bits=[n + i], attributes={}) for n, w in json.load(open('hints.json'))['words'] for i in range(w)})
json.dump(j, open('named.json', 'w'))
END
$Y -q -p "read_json named.json; opt_merge; opt_clean; write_json merged.json"
python3 "$here/slices.py" merged.json slices.json hints.json
# a core that fetches one word at a time
one=$(python3 -c "import json,sys; print('-DONE' if len(json.load(open(sys.argv[1]))['modules']['top']['ports']['ibus_resp_data']['bits'])==32 else '')" named.json)
go() { # go TOP OUT SOC
  $Y -q -p "read_verilog -lib -specify boxes.v; read_json slices.json; hierarchy -top top; proc; flatten; opt; memory_collect; memory_libmap -lib +/lattice/lutrams_trellis.txt -no-auto-block; techmap -map +/lattice/lutrams_map_trellis.v; opt; $3; synth_lattice -family ecp5 -top $1 -run begin:map_luts; techmap -map +/lattice/latches_map.v; abc9 -W 700; techmap -map boxes.v -D UNBOX; clean; synth_lattice -family ecp5 -top $1 $4 -run map_cells:edif; select -assert-none t:SLICE_LUT t:HARD_LUT; write_json raw_$2" > "$2.log" 2>&1 || { grep ERROR "$2.log"; exit 1; }
  python3 -c "import json; j=json.load(open('raw_$2')); j['modules']={'$1': j['modules']['$1']}; json.dump(j,open('raw_$2','w'))"
  python3 "$here/legal.py" "raw_$2" "$2"
}
go soc place.json "read_verilog -DAW=10 $one soc.v; hierarchy -top soc" & a=$!
go top gates.json "" -noiopad & b=$!
wait $a; wait $b; echo "$D"

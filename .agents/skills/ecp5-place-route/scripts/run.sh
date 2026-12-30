#!/bin/bash
# run.sh STEP DIR ...: places and routes a design for an LFE5U-85F, speed grade 8.  All files are in DIR.
#   prepare DIR MAPPED.json                                the tables of the chip, and a first placement by nextpnr: it packs the cells and chooses the pads (first.*); registers go directly behind their multiplexer
#   plan DIR NAME PLAN.py NAMES.json                       NAME: the placement of a floorplan, and its slowest paths
#   improve DIR FROM NAME [SECONDS SEED HEAT WIRE CROWD]   NAME: FROM (or first) after exchanges of cells; prints the longest path that is to be expected
#   route DIR NAME [GROWTH]                                the wires; a smaller GROWTH is slower and often better: 1.07 to 1.3
#   polish DIR NAME FROM GOAL [SECONDS SEED]               better wires for the slowest paths, from the routes of FROM (NAME itself, or the same design with a few cells elsewhere)
#   eco DIR FROM NAME GOAL [SECONDS ROUNDS SEEDS]          after route or polish: moves one cell of a slow path, routes only its wires again, keeps it if the routed times get better; ROUNDS times, from the best of SEEDS runs
#   extend DIR NAME OLDDIR OLDNAME GOAL [SECONDS SEED]     a new part in a finished chip: DIR has the places NAME; the wires of OLDNAME stay, only the new nets and what they disturb are routed
#   finish DIR NAME                                        NAME.config for the chip and NAME.wires for Lean, with the clock that nextpnr's rules give
#   check DIR NAME CHECK.lean CELLS [NAMES.json]           is this chip the netlist?  Each fault with its part, pin and wire; about 40 seconds
#   loops DIR NAME NAMES.json MHZ [WIRE]                   the paths that no placement can make fast enough (NAME: first, or a placement)
#   paths DIR NAMES.json MHZ [WIRE]                        the slow paths of mapped.json, before it is placed
#   missed DIR NAME PERIOD [NAMES.json]                    after finish: why a chip misses a period (in ps): gates, distance, detours, and between which words
#   crit DIR NAME NAMES.json [N PATTERN]                   after finish: the slowest paths, each wire as routed and as good as it could be: detour, distance or gates?
#   crowd DIR NAME X0 X1 Y0 Y1                             how full the wiring is, in %, in these columns and rows
#   trace DIR NAME NAMES.json START END [N]                after finish: the N slowest routes from one word to another (patterns), gate by gate
#   NEXTPNR: the program to use.  ARGS: more arguments for the first placement, such as --lpf pins.lpf.  ECP5_DB: the database of Project Trellis, if Python does not find it.
#   PADS: (absolute path) a small routed design with the same fixed pads; their connections are taken from there instead of first.json (give the same file to each step).
set -e; export LC_ALL=C; here=$(dirname "$(realpath "$0")"); N=${NEXTPNR:-yowasp-nextpnr-ecp5}; chip="--85k --speed 8 --freq 150 --timing-allow-fail"
py() { local p=$1; shift; python3 "$here/$p.py" "$@"; }
[ $# -ge 3 ] || { sed -n '2,/^set/{/^#/s/^# *//p}' "$0"; exit 1; }
step=$1; mkdir -p "$2"; old=$(realpath -m "${4:-.}")   # old: the other folder of `extend`
full=(); for a in "${@:3}"; do [ -f "$a" ] && a=$(realpath "$a"); full+=("$a"); done; cd "$2"; set -- "${full[@]}"
net() { py apply first.json "$1.pos" "$1.json"; py netlist "$1.json" "${PADS:-first.json}" first.sdf "$1.net" > /dev/null; }
case $step in
prepare)
  cp "$1" mapped.json; [ -f best.bin ] || { py chipdb fabric.txt; for p in best place route; do g++ -O3 -march=native -std=c++20 -pthread "$here/$p.cc" -o $p; done; ./best fabric.txt best.bin; }
  py resets mapped.json
  $N $chip --lpf-allow-unconstrained $ARGS --json mapped.json --write packed.json --textcfg first.config --sdf first.sdf > first.log 2>&1 || { tail -5 first.log; exit 1; }
  py direct packed.json first.json; py netlist first.json "${PADS:-packed.json}" first.sdf first.net; grep 'Max frequency' first.log | tail -1;;
plan)
  py floorplan place "$2" "$3" mapped.json first.json first.net fabric.txt "$1.pos"; net "$1"; py floorplan map "$2" "$3" mapped.json "$1.json" "$1.net"
  py floorplan slow "$3" mapped.json "$1.json" "$1.net" fabric.txt best.bin;;
improve) ./place fabric.txt best.bin "$1.net" "$2.pos" "${3:-600}" "${4:-1}" "${5:-80}" "${6:-6}" "${7:-20}"; net "$2";;
route) ./route fabric.txt best.bin "$1.net" "$1.routes" "${2:-1.15}" 16;;
polish) ./route fabric.txt best.bin "$1.net" "$1.new" from "$2.routes" "$3" "${4:-60}" "${5:-1}"; mv "$1.new" "$1.routes";;
eco)
  [ -x eco ] || g++ -O3 -march=native -std=c++20 -pthread "$here/eco.cc" -o eco
  for e in json net routes; do cp "$1.$e" "$2.$e"; done
  for k in $(seq "${5:-1}"); do
    for s in $(seq "${6:-2}"); do ./eco fabric.txt best.bin "$2.net" "$2.routes" "$2.eco$s" "$3" "${4:-60}" $((100 * k + s)) > "$2.eco$s.txt" 2>&1 & done; wait
    s=$(for s in $(seq "${6:-2}"); do echo "$(sed -n 's/^routed: \([0-9]*\).*/\1/p' "$2.eco$s.txt") $s"; done | grep '^[0-9]' | sort -n | head -1 | cut -d' ' -f2); echo "round $k: $(grep '^routed' "$2.eco$s.txt")"
    mv "$2.eco$s.routes" "$2.routes"; mv "$2.eco$s.pos" "$2.pos"; net "$2"; done;;
extend)
  n=$(basename "$3"); py carry "$old/$n.json" "${PADS:-$old/first.json}" "$old/$n.routes" "$1.json" "${PADS:-first.json}" "$old/first.sdf" first.sdf "$1.old"
  ./route fabric.txt best.bin "$1.net" "$1.routes" mix "$1.old" "$4" "${5:-60}" "${6:-1}";;
finish)
  py inject "$1.json" "${PADS:-first.json}" first.sdf "$1.routes" "$1.in.json"
  $N $chip --json "$1.in.json" --write "$1.done.json" --textcfg "$1.raw.config" --sdf "$1.done.sdf" --no-pack --no-place --router router1 > "$1.log" 2>&1 || { tail -5 "$1.log"; exit 1; }
  py ties first.json first.config "$1.done.json" "$1.raw.config" "$1.config"; py wires mapped.json "$1.done.json" "$1.wires"; py audit "$1.done.json" "$1.done.sdf";;
missed) py missed "$1.done.json" "$1.done.sdf" "$2" ${3:+"$3" mapped.json "$1.json" "$1.net"};;
crit) py crit "$1" "$2" "${@:3}";;
crowd) py crowd "$1.routes" "${@:2}";;
trace) py trace . "$1" "$2" "${@:3}";;
paths) py paths mapped.json "$1" "${@:2}";;
check) r=$(git -C "$here" rev-parse --show-toplevel); d=$PWD; cd "$r"; lake env lean --run "$2" "$3" "$d/$1.config" "$d/$1.wires" ${4:+"$4"};;
loops) py loops "$2" mapped.json "$1.json" "$1.net" "$3" ${4:-500};;
*) echo "no step $step"; exit 1;;
esac

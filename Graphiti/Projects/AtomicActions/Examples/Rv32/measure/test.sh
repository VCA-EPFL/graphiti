#!/bin/bash
# test.sh CORE.v|CORE.json [NAME]
#   Cycles of each program, then 32 random programs, then all of them with random delays.  Every result is checked.
#   CORE.json can be a netlist.json or a gates.json of map.sh.  The gates take about 10 minutes, the others about 2.
#   YOSYS: the program to use.  OUT: where to put the files, by default a new temporary folder.
set -e; export LC_ALL=C
here=$(dirname "$(realpath "$0")"); core=$(realpath "$1"); Y=${YOSYS:-yowasp-yosys}
D=${OUT:-$(mktemp -d)}/$(basename "${core%.*}"); mkdir -p "$D/random"; cd "$D"
RT=${CXXRTL:-$(find "$(dirname "$(realpath "$(command -v "$Y")")")/.." -path '*cxxrtl/runtime' -type d | head -1)}
cp "$core" "$here"/{slices,soc}.v .; core=$(basename "$core")  # some builds of Yosys only see this folder
case $core in *.json) read -r name one <<< "$(python3 -c "import json,sys; ((n, m),) = json.load(open(sys.argv[1]))['modules'].items(); print(n, '-DONE' if len(m['ports']['ibus_resp_data']['bits']) == 32 else '')" $core)"
  R="read_json $core"; [ "$name" = top ] || R="$R; rename $name top";; *) R="read_verilog -DSIM $core";; esac
build() { # build NAME DEFINES
  $Y -q -p "read_verilog -DAW=14 -DSIM $one $2 slices.v soc.v; $R; hierarchy -top soc; proc; flatten; clean; write_cxxrtl -g0 $1.cc" > $1.log 2>&1 || { tail -3 $1.log; exit 1; }
  g=(g++ $one -std=c++17 -I"$RT" -DCORE="\"$D/$1.cc\"" "$here/sim.cc" -o $1)  # for some netlists g++ does not finish when it optimizes
  timeout 60 "${g[@]}" -O1 -fno-tree-vrp -fno-gcse 2> $1.log || "${g[@]}" -O0 2> $1.log || { grep error $1.log | head -5; exit 1; }
}
build fast "" & a=$!; build slow -DDELAYS & b=$!; python3 "$here/programs.py" random 32 & c=$!; wait $a; wait $b; wait $c
own=$(ls "$here"/programs/*.bin); rand=$(ls random/*.bin)
run() { printf '%s\n' $2 | xargs -P 6 -n 1 timeout 900 ./$1 | sort; }
check() { # check NAME RESULTS HOW-MANY: a program without a result is an error too
  join <(sort "$2") - | awk -v t="$1" -v n="$3" '{ok=($2==$4); g+=ok; if(!ok) b=b" "$1} END {print t": "g+0" right, "(b?"wrong:"b:"none wrong") (NR==n?"":", without a result: " n-NR); exit b!="" || NR!=n}'
}
run fast "$(grep -v /dev.bin <<< "$own")" > cycles
awk '{printf "%s %d  ",$1,$2; s+=log($2)} END {printf "\ngeometric mean: %.0f cycles\n",exp(s/NR)}' cycles
set +e; bad=0
check "programs" "$here/programs/results.txt" 8 < cycles || bad=1
run fast "$rand" | check "random programs" random/results.txt 32 || bad=1
run slow "$own" | check "programs, random delays" "$here/programs/results.txt" 9 || bad=1
run slow "$rand" | check "random programs, random delays" random/results.txt 32 || bad=1
exit $bad

#!/bin/bash
# test.sh CORE.v|CORE.json [NAME]
#   Cycles of each program, then 32 random programs, then all of them with random delays.  Every result is checked.
#   YOSYS: the program to use.  OUT: where to put the files, by default a new temporary folder.
set -e; export LC_ALL=C
here=$(dirname "$(realpath "$0")"); core=$(realpath "$1"); Y=${YOSYS:-yowasp-yosys}
D=${OUT:-$(mktemp -d)}/$(basename "${core%.*}"); mkdir -p "$D/random"; cd "$D"
RT=${CXXRTL:-$(find "$(dirname "$(realpath "$(command -v "$Y")")")/.." -path '*cxxrtl/runtime' -type d | head -1)}
cp "$core" "$here"/{slices,soc}.v .; core=$(basename "$core")  # some builds of Yosys only see this folder
case $core in *.json) R="read_json $core";; *) R="read_verilog -DSIM $core";; esac
build() { # build NAME DEFINES
  $Y -q -p "read_verilog -DAW=14 -DSIM $2 slices.v soc.v; $R; hierarchy -top soc; proc; flatten; clean; write_cxxrtl -g0 $1.cc" > $1.log 2>&1 || { tail -3 $1.log; exit 1; }
  g++ -O1 -fno-tree-vrp -fno-gcse -std=c++17 -I"$RT" -DCORE="\"$D/$1.cc\"" "$here/sim.cc" -o $1 2> $1.log || { grep error $1.log | head -5; exit 1; }
}
build fast "" & a=$!; build slow -DDELAYS & b=$!; python3 "$here/programs.py" random 32 & c=$!; wait $a; wait $b; wait $c
own=$(ls "$here"/programs/*.bin); rand=$(ls random/*.bin)
run() { printf '%s\n' $2 | xargs -P 6 -n 1 timeout 100 ./$1 | sort; }
check() { join <(sort "$2") - | awk -v t="$1" '{ok=($2==$4); g+=ok; if(!ok) b=b" "$1} END {print t": "g+0" right, "(b?"wrong:"b:"none wrong"); exit b!=""}'; }
run fast "$(grep -v /dev.bin <<< "$own")" > cycles
awk '{printf "%s %d  ",$1,$2; s+=log($2)} END {printf "\ngeometric mean: %.0f cycles\n",exp(s/NR)}' cycles
set +e; bad=0
check "programs" "$here/programs/results.txt" < cycles || bad=1
run fast "$rand" | check "random programs" random/results.txt || bad=1
run slow "$own" | check "programs, random delays" "$here/programs/results.txt" || bad=1
run slow "$rand" | check "random programs, random delays" random/results.txt || bad=1
exit $bad

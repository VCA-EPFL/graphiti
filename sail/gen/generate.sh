#!/usr/bin/env bash
# Makes ../Lean_RV32I, the official Sail model of RISC-V for RV32I, in Lean.
# Runs in the container of ../docker/Containerfile.  See ../README.md.
set -euo pipefail
W=/work
MODULES="$(sed -e 's/#.*//' $W/gen/sail-modules.txt | tr -s '[:space:]' ' ')"
OUT="$(mktemp -d)"
cd $W/src/sail-riscv/model
mkdir -p ../build/model
VER="$(sail --version | sed -E 's/^Sail ([0-9.]+).*/\1/')"
sail --strict-var --strict-bitvector --strict-exponentials --require-version "$VER" \
  --memo-z3 --memo-z3-path ../build/model/sail_smt_cache \
  --config $W/gen/sail-config-rv32i.json \
  --lean --lean-output-dir "$OUT" --lean-force-output \
  --lean-non-beq-type instruction --lean-non-beq-type ExecutionResult --lean-non-beq-type Step \
  $EXTRA \
  --lean-import-file ../handwritten_support/RiscvExtras.lean \
  --lean-import-file $W/gen/Hooks.lean \
  --lean-lib-path $W/lean-sail \
  -o Lean_RV32I $MODULES riscv.sail_project
rm -rf $W/gen/raw && cp -r "$OUT/Lean_RV32I" $W/gen/raw

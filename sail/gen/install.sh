#!/usr/bin/env bash
# usage: install.sh DIR : takes the output of sail in DIR (gen/raw), and makes ../Lean_RV32I.
# These are all the changes to what sail wrote.  They are the ones of xv6iris/tools/regen_sail_model.sh.
set -euo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; OUT="$G/../Lean_RV32I"
mkdir -p "$OUT"; rm -rf "$OUT/LeanRV32I" "$OUT/LeanRV32I.lean"
cp -r "$1/LeanRV32I" "$1/LeanRV32I.lean" "$1/lakefile.toml" "$OUT/"
cp "$G/../lean-sail/lean-toolchain" "$OUT/"
M="$OUT/LeanRV32I"
sed -i 's|path = "/work/lean-sail"|path = "../lean-sail"|; s|name = "Sail"|name = "lean-sail"|' "$OUT/lakefile.toml"
# 1. A namespace that sail no longer makes.
sed -i 's/^open LeanRV32I\.Defs$/open LeanRV32I/' "$M/RiscvExtras.lean"
# 2. The types of the memory events are those of this model.
sed -i -e 's/(req : Mem_write_request n vasize (BitVec pa_size) ts arch)/(req : Mem_write_request n vasize Arch.pa Arch.translation Arch.arch_ak)/' \
  -e 's/(req : Mem_read_request n vasize (BitVec pa_size) ts arch)/(req : Mem_read_request n vasize Arch.pa Arch.translation Arch.arch_ak)/' \
  -e 's/abbrev sail_barrier (a : α) : SailM Unit/abbrev sail_barrier (a : Arch.barrier) : SailM Unit/' \
  -e 's/ \[Arch\]//g' "$M/SpecializationV1.lean"
# 3. Many `pure` statements in a row make the elaborator very slow.
sed -i 's/(pure (print_/(discard <| pure (print_/g' "$M"/*.lean
# 4. Widths that depend on constants of the configuration are computed.
sed -i -e 's/(if ( 32 = 32  : Bool) then 34 else 64)/34/g' -e 's/(if ( 32 = 32  : Bool) then 9 else 16)/9/g' \
  -e 's/(if ( false  : Bool) then 4 else 5)/5/g' "$M"/*.lean
# 5. A constant of the configuration is a tree with one leaf.
python3 - "$M/SpecializationV1.lean" <<'P'
import sys
p = sys.argv[1]; s = open(p).read()
old = "  match x.run default with\n  | .ok x _ => x\n  | _ => default"
assert old in s
open(p, "w").write(s.replace(old, "  match x with\n  | .pure x => x\n  | _ => default"))
P
# 6. Lean 4.34 has a statement `assert`: the function of the model needs quotes.
sed -i -E 's/(^|[^A-Za-z_.])assert /\1«assert» /g' "$M"/*.lean

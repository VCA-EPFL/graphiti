cd "$(dirname "$0")/../Lean_RV32I"; time lake build 2>&1 | grep -v "^✔\|^ℹ"

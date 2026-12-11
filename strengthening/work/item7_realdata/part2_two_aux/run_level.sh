#!/bin/bash
# Called from this folder at nice 10, after compile.sh.
set -euo pipefail
source ./env.sh
export PART2_LEVEL="${1:-95}"
case "$PART2_LEVEL" in
    95) out=. ;;
    99) out=level99 && mkdir -p "$out" ;;
    *) exit 2 ;;
esac
for step in verify_rules coverage refresh_intervals real semi_synthetic; do
   "$PY" -Bu "$step.py" >"$out/$step.log" 2>&1
done

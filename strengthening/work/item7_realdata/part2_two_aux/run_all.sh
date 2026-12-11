#!/bin/bash
# From this folder, run bash run_all.sh. Four workers plus parent, one BLAS thread per process.
set -euo pipefail
if [[ -z "${PART2_NICED:-}" ]]; then
   export PART2_NICED=1
   exec nice -n 10 bash "$0"
fi
source ./env.sh
bash compile.sh >compile.log 2>&1
for level in 95 99; do
  bash run_level.sh "$level"
  export PART2_LEVEL="$level"
  out=.
  if [[ "$level" == 99 ]]; then out=level99; fi
  for part in validate validate_semi_synthetic plot_real plot_semi_synthetic; do
    "$PY" -Bu "$part.py" >"$out/$part.log" 2>&1
  done
done

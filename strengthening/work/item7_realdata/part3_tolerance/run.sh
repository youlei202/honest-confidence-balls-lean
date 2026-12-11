#!/bin/bash
# From this folder use bash run.sh. At most two Python workers.
set -euo pipefail
cd -- "$(dirname -- "$0")"
source env.sh
priority=$("$PY" -c 'import os;print(os.nice(0))')
if ((priority<10)); then exec nice -n "$((10-priority))" bash ./run.sh; fi
exec > run.log 2>&1
printf 'Input and compilation\n'
sha256sum ../prepared/vaccine_waves.csv ../prepare_vaccine.py ../../item1_rule/{rule_family,calibrate_grid}.py
"$PY" -c 'import model,os,platform,numpy,scipy,matplotlib; print("input",len(model.source()),"nice",os.nice(0),"python",platform.python_version(),"numpy",numpy.__version__,"scipy",scipy.__version__,"matplotlib",matplotlib.__version__)'
g++ --version
for file in quadrature mc; do
  g++ -std=c++17 -O3 -fPIC -shared "$file.cpp" -o "$file.so"
done
run_surveys() {
  local script="$1" pid_a pid_b status=0
  printf 'Running %s\n' "$script"
  "$PY" -u "$script.py" A > "${script}_A.log" 2>&1 & pid_a=$!
  "$PY" -u "$script.py" B > "${script}_B.log" 2>&1 & pid_b=$!
  wait "$pid_a" || status=1
  wait "$pid_b" || status=1
  return "$status"
}
run_surveys calibrate
run_surveys verify
run_surveys simulate
for file in bounds semi-synthetic_positions semi-synthetic_figure semi-synthetic_checks; do
  printf 'Running %s\n' "$file"
  "$PY" -u "$file.py" > "$file.log" 2>&1
done
printf 'All checks passed\n'


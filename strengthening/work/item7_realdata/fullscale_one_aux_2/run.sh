#!/usr/bin/env bash
set -eu -o pipefail
cd -- "$(dirname -- "$0")"
# Run the entire workflow at nice 10 or lower priority. Each parallel phase has four worker processes.
priority=$(ps -o ni= -p "$$")
if (( priority < 10 )); then exec nice -n "$((10-priority))" bash ./run.sh "$@"; fi
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=''
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export TMPDIR="$PWD" MPLCONFIGDIR="$PWD/.mpl" XDG_CACHE_HOME="$PWD/.cache"
PY=python
run_stage() {
    local file="$1" log="$2"
    shift 2
    echo "Running $file.py"
    "$PY" -I -B -u "$file.py" "$@" > "$log.log" 2>&1 || { tail -40 "$log.log"; exit 1; }
}
for component in accumulate quantile; do
    g++ -std=c++17 -O3 -fPIC -shared -ffp-contract=off "$component.cpp" -o "$component.so"
done
run_stage frame frame
run_stage calibration calibration
run_stage verify_cap cap_checks
sha256sum calibration.csv cap_checks.csv geometry.csv coordinates.csv > locked_design.sha256
run_stage pool quantile
run_stage calibration_mc calibration_mc
run_stage draw draw
run_stage measure measure
run_stage audit audit
run_stage crosscheck crosscheck
run_stage figures figures
sha256sum -c tables.sha256
if [[ "${1-}" == "--replay" ]]; then
    run_stage draw replay --replay
    run_stage calibration_mc calibration_mc_replay
    run_stage measure remeasure
    sha256sum -c tables.sha256 >> replay.log
fi
run_stage report report
run_stage check_delivery delivery --clean
echo 'All stages passed.'

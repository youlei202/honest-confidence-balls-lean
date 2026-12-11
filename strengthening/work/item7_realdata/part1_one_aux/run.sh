#!/usr/bin/env bash
set -eu -o pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=''
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 BLIS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export TMPDIR="$PWD" MPLCONFIGDIR="$PWD/.mpl" XDG_CACHE_HOME="$PWD/.cache"
export PYTHONHASHSEED=0
PY=python
current=$(ps -o ni= -p "$$")
increment=$((10-current))
if ((increment<0)); then increment=0; fi
run_stage() {
    echo "Running $1.py at nice 10"
    nice -n "$increment" "$PY" -u "$1.py" > "$2.log" 2>&1 || { tail -30 "$2.log"; exit 1; }
}
run_stage calibrate calibration
run_stage check_quadrature quadrature
run_stage rules transfer_test
run_stage screen screen
run_stage observed observed
run_stage semi_synthetic_gain semi_synthetic_gain
run_stage fig_real fig_real
run_stage fig_semi_synthetic fig_semi_synthetic
run_stage audit audit
run_stage audit_semi_synthetic audit_semi_synthetic
echo "Completed both levels and audits."

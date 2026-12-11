# Source from the output directory. Keep all caches, compiler temporaries and bytecode local or disabled.
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export CUDA_VISIBLE_DEVICES='' PYTHONDONTWRITEBYTECODE=1
export PY=python TMPDIR="$PWD" MPLCONFIGDIR="$PWD/.mpl" XDG_CACHE_HOME="$PWD/.cache"

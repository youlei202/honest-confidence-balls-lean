# Finite-sample confidence-ball experiments

This directory contains a Monte Carlo companion to *Honest confidence balls with
auxiliary data*. The Gaussian solver and the frontier routines under `code/`
come from the paper's computational supplement (paper revision `d05d91d`).
The new procedures and simulations live here alongside those copies.

## Reproduce

From this directory, with Python 3.11:

```bash
python3.11 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 .venv/bin/python -m unittest -v test_balls
.venv/bin/python run_all_simulations.py --fast --workers 8
.venv/bin/python render.py results/fast
.venv/bin/python run_all_simulations.py --interleave --workers 24
.venv/bin/python render.py results/full --figures figures
```

The smoke run has 106 points and 2,898 draws. The production design has 1,996
points and 41,230,000 draws. In a draw some studies run several conic solves,
most notably the 19.38 million draws in 2A–2C. Allow several hours on a machine
with a few dozen cores. `--parts 4S` runs the extra Gaussian control only.
`--parts 2B 2C` selects individual studies. `--seed` defaults to 624008.
Reuse the same command after an interruption: completed results and complete
100-draw batches are checkpointed, and the next run skips them. Workers
operate on independent streams, so scheduling, worker count and interleaving
have no effect on the observations. Concurrent runners may share a result
directory only when their selected parts are disjoint.

Each point produces JSON with its configuration, Monte Carlo sample size, each
coverage/selection/joint-success count, and equal-tailed 95% Clopper–Pearson
intervals. Each method includes median, 95th, 99th and requested confidence
quantiles of squared radii, scaled by both (L/n) and (d/n). The confidence
quantile is an empirical order statistic. A false `tail_resolved` means the
expected number of samples in the tail is less than one. The reported rank then
saturates at the sample maximum, and the table prints a dash. Even a few
expected failures give a noisy tail estimate. These intervals are pointwise.

`render.py` produces four vector PDFs, a representative booktabs table,
a design/completion manifest and `supplement_simulations.tex` in the
selected result directory. Use the latter with `graphicx`, `amsmath`,
`booktabs`, and `longtable`. Remaining grid points, if any, are counted
in the figure and supplement labels. Raw data and experimental findings
from the smoke and full runs remain in their own directories.

## Procedures and benchmarks

- The single-auxiliary shortcut tests for a strictly feasible Gram witness
  whose minimum affine loss exceeds the trusted cap. On such draws the
  certified procedure returns the cap for every weight. The test suite checks
  the shortcut against direct Clarabel solves, and unresolved draws use the
  original solver. The critical-regime analytical diagnostic quantile uses
  the exact noncentral chi-square survival function. Its ideal Gram envelope
  is obtained numerically, and the returned implementation's trusted cap
  remains available separately.
- The two-auxiliary procedure caches both nominal contact fits and tests each
  competing label. Each of the two tests for a particular label spends
  (delta/12) on rejecting its competitor. The Gaussian procedure considers
  both supported labels and spends the remaining calibration budget on the
  candidate balls. The metadata distinguish a passing label, a passing wrong
  label and simultaneous passes. Practical-dimension profiles use (d/L)
  for that setting. The critical plot shows (d/L=1) and the two theoretical
  contact corrections. Pass probabilities describe typical observed Grams;
  the paper's transition concerns a joint-success guarantee at a much smaller
  failure probability. `revealed_gls` is the exact chi-square ball of the
  generalized least-squares center using the two known unbiased studies.
  `revealed_pair_matched` uses that center with the same cutoff as the labeled
  pair inside the adaptive rule. Both use a replay of the original Gaussian
  draws. `revealed_face_only` is the original three-study single-face
  optimization comparator.
- In the high-dimensional setting the guard takes the trusted fallback at
  d = 100, 300, and 1,000. The enlarged grid adds d = 5,000, 20,000, and
  50,000, where the guard permits adaptation. The two directions spanning
  the biases use explicit Gaussian draws. Their orthogonal complement
  contributes an independent central Wishart Gram, which gives exact
  distributions of the fitted weights, squared center errors and radii
  without generating every coordinate. The plots give the angle-dependent
  limits and the remaining finite calibration overhead.
  For four auxiliaries, label permutations reduce to one reliable subset
  for each (q) under identity covariance. The critical benchmark is the
  numerical enclosure from the paper's finite mixture enumeration with
  coarse simplex weights. The empirical maximum is over the specified
  directional placements and four lengths.
- Raw arrays have shape `(n, d, m)` or are flattened in feature-major order.
  With an unknown covariance and flat rows the default is three studies.
  The practical covariance pilot projects differences onto the known
  repeated-block structure, takes medians of diagonal and polarized
  quadratic forms, and repairs positive definiteness. The practical raw
  rule accounts for smoothing variance and calibrates using the main-sample
  size. Gaussian rows have independent feature blocks; the Laplace and
  Student laws mix by a common scale per row and have dependent blocks.
  The Student rule uses an independent geometric-median location and
  replaces outlying rows by that location, with the geometric mean of
  the two weak-regime radius scales. The known-bias reference is a
  revealed-label Gaussian calibration applied to the full raw mean.
- The extra exponential S16-schedule control uses d = 20, delta = .05,
  c = 3.15 and n = 50,000, with 63 groups of 242 pairs. The estimated
  covariance uses 30,492 pilot rows and leaves N = 19,508 main rows. The
  finite reference scales the estimated covariance by (1 + sigma²)/N,
  including the independent smoothing variance. The deliberately
  miscalibrated reference scales it by 1/n and is reported as
  estimated_total_ref. Both variants use the same pilot, mean and smoothing
  draw. Gaussian pair sums and pair differences are independent, allowing
  the Wishart shortcut. The known-covariance variant uses all n rows.
  “S16 schedule” specifies the group sizes: the group constant is one and
  zeta is about .254 for this control. The original control output is
  preserved under results/revision-1.

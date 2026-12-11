# Result 2: finite-sample rules and comparators on common draws (Studies 1A and 2A)

This folder is a copy of the repository's simulation suite (`../../../simulations/`) with new procedures added to
Study 1A (one auxiliary study) and Study 2A (two auxiliary studies). Every new procedure is evaluated on the same
generated draws as the manuscript's procedures of its study. The general documentation of the suite (all studies,
output fields, figures) is `../../../simulations/README.md`; this file describes only what is new.

## Result

**One auxiliary (Study 1A).** 252 settings: δ ∈ {.05, .01, .001}, d ∈ {5, 10, 25, 50}, 21 bias values
c = 0, .25, …, 5 (bias length c√L in the first coordinate of the auxiliary mean, L = log(1/δ), n = 1); 50,000 draws
per setting, 100,000 at δ = .001.

- The grid-calibrated gated rule of result 1 (`gated_stein`, calibration from `../item1_rule/`) has estimated
  coverage consistent with its level: its smallest coverage over the 21 bias values is .9511–.9531 at 95%,
  .9903–.9910 at 99% and .99898–.99909 at 99.9%. The only value below the level (.99898 at d = 5, δ = .001) is 0.2
  Monte Carlo standard errors below it; the exact trusted ball has smallest values 0.7 to 2.6 standard errors below
  the level on the same grid. The certified variant (`gated_stein_certified`, d = 25, δ = .05) has smallest coverage
  .9530.
- At zero bias and d ≥ 10 the gated rule reports a ball strictly smaller than the trusted ball with probability
  .960–.971 at 95% (.991–.999 at the smaller δ). At d = 5 the calibration grid has no improving rule
  and the gated rule never reports a smaller ball.
- Test-then-pool (smallest coverage .709–.754), the bias-tolerance region (.000–.306, at the largest bias) and both
  robust mixture priors (.361–.996 and .318–.994) fall below the level somewhere on the bias grid at every (d, δ)
  pair, each time by about 25 standard errors or more.
- The manuscript's one-auxiliary rule (`proposed`) covers (smallest coverage .9969 at 95%), but at zero bias its
  covered-quantile radius is 1.07–1.31 times the trusted one and it reports a strictly smaller ball with probability
  at most .2025.

Table: `results/prod_1A_v2_summary.md`.

**Two auxiliaries (Study 2A).** 612 settings: δ ∈ {.05, .01}, d ∈ {20, 40, 80}, nominal label 1 or 2, 51 bias
values c from 0 to 4.5 (bias c√L in the first coordinate of the auxiliary study that does not carry the label),
the worked covariance Γ, n = 1; 20,000 draws per setting.

- No method is below its level beyond sampling noise. Smallest coverage at 95% / 99%: manuscript's rule
  .9970 / .9993, hybrid .9937 / .9985, screened union .9943 / .9985, exact-pivot hull .9938 / .9990.
- The hybrid of an exact-pivot hull and a screened union has a smaller empirical radius than the manuscript's rule in
  612 of 612 cells, by the 1 − δ quantile of the radius among covered draws and by the median radius (ratio .42 to
  .97).
- The hull alone is larger than the trusted ball in 5 cells (99%, d = 20, large bias; up to 1.073 times);
  the screened union alone is larger than the manuscript's rule before identification at d = 40 and 80
  (at zero bias).
- **There is no reviewed proof of honesty for the hull, the union or the hybrid.** Their calibration arguments have
  not been written up or reviewed as a theorem. The simulation is evidence, not a proof.

Discussion, limits and the full table: `results/prod_2A_summary.md`.

**External comparators.** The bias-tolerance region and the robust mixture priors in Study 1A are analogues built
for this test from the cited principles (see "Methods" below); they are not the published procedures, and the
choices made here are not attributed to the cited authors.

## How far it has been checked

- **Unit tests** (`test_balls.py`, `test_item2.py`; 17 tests, all pass; `results/tests.log`).
  - Each new 1A rule reproduces, at d = 25, δ = .05 and bias length 0, 3, 6.36 and 9 with 200,000 draws each, the
    coverage and small-ball probability computed by quadrature with result 1's `Quad` class
    (`../item1_rule/rule_family.py`). All 64 comparisons (eight rules, four bias lengths, two probabilities) are
    within three Monte Carlo standard errors; the largest gap is 2.50 standard errors (grid-gated coverage at
    6.36). For the two mixture priors the reference evaluates the posterior radius independently at the quadrature
    nodes by CDF bisection and integrates the small-ball intervals with the law of T; the simulation itself uses
    root finding of the survival function.
  - The 2A rules reproduce reference joint widths from the independent check scripts `../../check_hull.py` and
    `../../check_hybrid.py` (grid-based re-implementations) within a three-standard-error rank band (32,768
    observations, d = 40, label 1; width = 1 − δ quantile of n r²/L with a missed draw counted as infinite):

    | δ | c | Rule | Measured | Reference |
    |---:|---:|---|---:|---:|
    | .05 | 0 | exact_pivot_hull | 2.9593 | 2.964 |
    | .05 | 2.73 | exact_pivot_hull | 5.3639 | 5.381 |
    | .01 | 3.35 | screened_union | 1.9748 | 1.975 |
    | .05 | 0 | hybrid | 3.1957 | 3.202 |
    | .05 | 2.73 | hybrid | 5.1425 | 5.156 |
    | .01 | 3.35 | hybrid | 1.9748 | 1.975 |

    The hull and hybrid references are printed by the check scripts, which multiply squared radii by 1.002 for grid
    interpolation. Neither script prints a width for the screened union alone: its row is compared with 1.975, the
    hybrid's reference at that row, where the two coincide (the analysis that introduced the rules gave 1.97). At 99%
    the screen and hybrid quantile sits on the surviving-pair radius atom, so the upper rank band extends well above
    it.
  - Further tests: draw streams and routing (the new 1A and 2A methods see the suite's draws), fallback modes of the
    calibration, and the boundary conventions of the new summary events.
- **Production spot check** (`spot_2A.py`, 200,000 fresh draws per row; `results/prod_2A_spot.txt`): the suite's
  rules agree with the reference values within 0.6%; the largest gap is 5.292 against 5.323 (label 2, c = 2.73);
  the analysis that introduced the three rules reported 5.28 there.
- **Common draws with the repository suite.** In Study 1A the new methods use the same `x` and `Y − X` as the
  manuscript's methods. In Study 2A the draws of a batch are generated in one call instead of one call per draw;
  NumPy's generator gives the same numbers either way. `same_draws.py` runs one 100-draw batch of a Study 1A
  setting with a given code folder and saves the `trusted` and `proposed` arrays; with `../../../simulations` and
  with this folder (d = 25, δ = .05, c = 2.75) the arrays are identical.
- **Smoke run** (`--fast`, 18 settings of 1A and 2A): all settings complete (`results/fast.log`). In the
  per-setting JSON output (not included; reproducible in seconds) the trusted method has no strictly smaller ball and
  its covered-and-not-larger count equals its coverage count everywhere.

## Methods

Squared radii and squared centre errors are in squared observation units; both studies use n = 1 and the target
is 0. Each method returns, per draw, the squared radius and the squared distance of its centre from the target.

### One auxiliary (`single_rules.py`)

Write `q = χ²_d.isf(δ)`, `D = Y − X`, `T = ‖D‖²/2` and `m(u) = X + uD`. Define `u_a(T) = min(1, a/(2T))` for
positive T; at T = 0 every weight gives the same centre.

| Method | Centre and squared radius |
|---|---|
| `gated_stein` | Read the margin-.05 row of `grid_calibration.json` for (d, δ). When `best.ratio < 1` and `T ≤ best.gate`, use `m(best.w), best.kappa`; otherwise `m(u_a), c2` (fields `a`, `c2`). A null best or ratio ≥ 1 disables the gate for all draws. The calibrated outer radius can exceed q. |
| `gated_stein_certified` | Only at d = 25, δ = .05: `m(1/3), 24.5` for `T ≤ 39`, and `m(u_17.66), q` otherwise (unrounded quantile). Result 1 (`../item1_rule/`) gives a certificate for this rule; its assumptions are stated there. |
| `gated_fallback` | Same setting and small branch; otherwise the ball `X, χ²₂₅.isf(.001)`. |
| `stein_sphere` | `m(u_a), q` everywhere, with the same a as the grid rule. |
| `test_then_pool` | `m(.5), q/2` for `T ≤ q`, and `X, q` otherwise. Not honest; shown to display the failure of a nominal post-test ball. |
| `bias_tolerance` | Bias-tolerance (sensitivity) region; see below. |
| `robust_map_50`, `robust_map_80` | Robust mixture priors; see below. |

`grid_calibration.json` is a snapshot of result 1's calibration grid (SHA-256
`a227e8bc739d3cb565b17da02e6204b7b0af2b558f8cae5656db06a1d0f00c0e`). Each 1A output records the active calibration
and its mode in `method_metadata.gated_stein`. For a (d, δ) without a row, `c2 = q` and the gate is disabled; for
d ≥ 4, a is `floor(1000 × .9995 × a₀)/1000` with a₀ the positive root of `(d−3) asinh(√(q/a₀)) = √(q a₀)` (the
cutoff convention of the grid program), and a = 0 for d ≤ 3. Every production setting has a grid row; rows without an
improving rule occur at d = 5.

**Bias tolerance.** Centre `m(.5)`. The user adopts the coordinate box `|bias_j| ≤ B`, `B = f √(q/d)`, whose corners
have bias length `f √q`, a choice in trusted-radius units (`tolerance_fraction`, default f = .5). Under bias b,
`2‖m(.5) − θ‖²` is noncentral χ² with d degrees of freedom and noncentrality `‖b‖²/2`; its upper quantile is
largest at a corner, so `R² = ncχ²_d.isf(δ, d B²/2)/2`. The guarantee is uniform over the chosen box only; the
simulation also evaluates biases outside it. Source of the construction: Lin, Bickel and Ding (arXiv:2602.16310),
§4.1 and §4.3 (precision-weighted region, Theorem 4.1), bounded-coordinate Gaussian sensitivity region. The primary
text consulted contains Assumption 4.1, the trusted ellipsoid and the coordinate-bound display but ends before the
full text of §4.3, which was available only as a secondary summary. The isotropic quantile above follows directly
from the stated Gaussian model; the tolerance is specified in raw coordinates to avoid any ambiguity about
standardization.

**Robust mixture prior.** Prior weights π = .5 and .8 on the informative component. Conditional on Y the prior is
`π N(Y, I) + (1 − π) N(Y, vI)`, the weak component proper and centred at Y for translation equivariance
(`vague_variance`, default v = 9). With likelihood `X | θ ~ N(θ, I)` and V = 1 + v, the posterior informative weight is

```
p = expit(logit(π) + (d/2) log(V/2) − T (1/2 − 1/V)).
```

The posterior components have means `m(.5)`, `m(1/V)` and scalar variances `s₁ = .5`, `s₂ = v/V`. With `u₁ = .5`,
`u₂ = 1/V`, `u = p u₁ + (1 − p) u₂`, the reported ball is centred at the posterior mean `m(u)`; with
`λ_j = 2T (u_j − u)²/s_j` its squared radius r is the unique solution of

```
p SF_ncx²(r/s₁; d, λ₁) + (1 − p) SF_ncx²(r/s₂; d, λ₂) = δ,
```

the smallest radius with posterior mass 1 − δ about that centre (bracketed roots, absolute tolerance 10⁻¹¹, relative
tolerance 10⁻¹³). A weak component centred at Y still borrows from Y under conflict; its finite variance and both
prior weights are modelling choices. Source of the robustification principle: Schmidli et al. (2014), *Robust
Meta-Analytic-Predictive Priors in Clinical Trials with Historical Control Information*, Biometrics,
doi:10.1111/biom.12242 (abstract; the full article was not consulted). The normal vector prior is an analogue
specified for this test; its conjugate update and credible-ball calculation are derived above. No subsection of the
article was verified for this vector construction, and these choices are not attributed to the authors.

### Two auxiliaries (`two_aux_rules.py`)

For each label j = 1, 2 let aⱼ be the GLS weights on columns (0, j) of the observation matrix Z, extended by zero on
the remaining column: on the pair, `a_pair = Γ_pair⁻¹1/(1ᵀΓ_pair⁻¹1)`. Write `m_j = Z a_j`, `s_j = a_jᵀ Γ a_j`,
`D = m₂ − m₁` and `t = ‖D‖`. The methods use only the observations and Γ; the configured label only decides which
auxiliary receives the simulated bias.

- **Screened union** (`screened_union`). Internal error α = .1δ. Let `d_j = Z_j − Z_0`, C their 2 × 2
  per-coordinate covariance, k the other label, `β = C_kj/C_jj` and `W = d_k − β d_j`. Keep j if
  `−sign(β) d_jᵀW ≤ Φ⁻¹(1 − α/2) √C_jj ‖W‖` (the product form keeps a label when the residual vanishes). Each
  survivor has centre `m_j` and radius `r_j = √(s_j χ²_d.isf(α/2))`. One survivor: report its ball. None: the
  trusted centre with squared radius `Γ₀₀ χ²_d.isf(α)`. Two: `R = max(r₁, r₂, (t + r₁ + r₂)/2)`, centred at the
  larger ball's centre under containment and at `m₁ + ((R − r₁)/t) D` otherwise.
- **Exact-pivot hull** (`exact_pivot_hull`, α = δ). Set `g = √(1 − α)`, `Q_j = s_j χ²_d.ppf(g)`,
  `h² = Beta(.5, (d−1)/2).ppf(g)` and `b_j = (a₂ − a₁)ᵀΓa_j/s_j`. The centre is `m₁ + xD`, with offsets `u₁ = x`,
  `u₂ = x − 1`. On face j write `b = b_j`, `u = u_j`, `H = t²/[b²(1 − h²)]`, `A = 1 + 2ub(1 − h²)`; the worst
  squared loss is the maximum of `(ut)² + Ae + 2|u|th√[e(1 − e/H)]` over `0 ≤ e ≤ min(H, Q_j)`, evaluated at the
  clipped root `e = (H/2)(1 + A/hypot(A, 2|ub|h√(1 − h²)))` (at H = 0 only e = 0 is feasible; at b = 0 the loss is
  `(ut)² + Q_j + 2|u|th√Q_j`). The maximum of the two face losses is minimized over x ∈ [−2, 3] by 38 ternary
  iterations, and `64 ε (1 + loss + t² + max Q_j)` is added at the returned x (ε the float64 machine epsilon). The
  cutoffs are exact χ² and Beta quantiles; the argument that this calibration makes the hull honest has not been
  written up or reviewed. The check scripts approximate the same hull on a grid with a factor 1.002; this
  implementation evaluates the analytic face maximum on each observation and needs no interpolation factor.
- **Hybrid** (`hybrid`). The hull at α = .5δ and the screen at α = .1δ; report the smaller ball, the hull at
  equality.

### Summary columns (`stats_mc.py`)

Let `C = {error² ≤ R²}` and `R_T²` the trusted squared radius of the same draw. All probabilities keep counts,
totals, rates and equal-tailed pointwise 95% Clopper–Pearson intervals.

| Field | Event or statistic |
|---|---|
| `joint_limit_target` | The suite's former `joint`: coverage and normalized radius at most the theoretical limiting target (L/n or d/n units). |
| `covers_and_not_larger_than_trusted` | `C and R² ≤ R_T²`. |
| `joint_at_target` | `C and R² ≤ finite_target_radius2` (raw units). |
| `p_small` | `R² < R_T²`, regardless of coverage. |
| `covered_and_smaller` | `C and R² < R_T²`. |
| `covered_q_conf_radius2` | Inverse empirical CDF at 1 − δ of R² among covered draws (raw units); null if no draw is covered. |

Comparisons with a target are inclusive; "smaller" is strict. The 1A finite target is the grid κ (also when the
recorded rule does not improve) and otherwise the sole outer squared radius; the 2A default is half the trusted
squared radius, `Γ₀₀ χ²_d.isf(δ)/2`, a configurable width benchmark; other studies default to the trusted (or
Gaussian reference) squared radius. The covered-draw quantile has a covered-draw denominator, unlike the reference
joint width above, which uses all draws.

## Differences from `../../../simulations/`

| File | Status and change |
|---|---|
| `code/*.py`, `theory.py`, `requirements.txt` | Identical to the repository copies. |
| `single_rules.py`, `two_aux_rules.py`, `grid_calibration.json` | New: the rules above and the frozen calibration input. |
| `studies.py` | 1A: the new rules are computed on the same `x` and `Y − X`. 2A: the draws of a batch are generated in one call (same numbers as the per-draw calls) and the three two-auxiliary rules are evaluated on them; the manuscript's methods still run in the per-draw loop. |
| `design.py` | Finite targets and comparator parameters added to the 1A and 2A configurations. The seed derivation excludes these fields, so the draws are those of the repository suite for the same seed, batch and replication. |
| `stats_mc.py` | `summarize` takes the trusted and finite-target squared radii and returns the fields above; `joint` is renamed `joint_limit_target`. |
| `run_all_simulations.py` | Passes the new summary arguments; records the active 1A calibration (`method_metadata`) and the finite target in each JSON; adds the new modules and the calibration snapshot to the source digest; logs worker-seconds per study; default `--workers` 8 instead of 24. |
| `render.py` | The first table shows coverage, `joint_limit_target`, the two finite-sample joint events, `p_small` and the covered quantile; a companion table keeps the unconditional radius quantiles. |
| `test_balls.py` | The existing summary test follows the new signature and field name. |
| `test_item2.py` | New accuracy, stream, fallback and boundary tests. |

Old aggregate JSON lacks the paired counts needed for the new columns. Configuration hashes include the new target
and rule settings; draw seeds do not. Updating the calibration requires a new snapshot and a new output directory.

## Production runs

```
python run_all_simulations.py --parts 1A --workers 10 --output results/prod_1A_v2
python run_all_simulations.py --parts 2A --workers 24 --output results/prod_2A
```

Seed 624008 (the default). 1A: 16,800,000 draws, 4,968 worker-seconds. 2A: 12,240,000 draws, 499,386
worker-seconds (about 5 h 50 min on 24 processes). Workers use independent streams, so the worker count does not
affect the results. Environment: Python 3.10, NumPy 2.2.6, SciPy 1.15.3, CVXPY 1.7.5, Clarabel 0.11.1, Matplotlib
3.9.2, SCS 3.3.2; `requirements.txt` (copied from the suite) pins newer versions. `single_rules.py` needs
`scipy.optimize.elementwise` (SciPy ≥ 1.15).

The per-setting JSON output (about 17 MB) is not included, so the summary scripts can only be rerun after a
production rerun. Included:

- `results/prod_1A_v2_cells.csv`, `results/prod_2A_cells.csv`: one row per setting and method with the coverage
  count and total, the count covered and strictly smaller than the trusted ball, the covered-draw 1 − δ quantile of
  the squared radius and the median of n r²/L (`cell_table.py`);
- `results/prod_1A_v2_summary.md` (`summarize_1A.py`); `results/prod_2A_summary.md` (discussion, limits, the output
  of `summarize_2A.py`, `analyze_2A.py` and `spot_2A.py`), with the raw outputs `results/prod_2A_summary_raw.txt`,
  `results/prod_2A_analysis.txt` and `results/prod_2A_spot.txt`;
- `results/prod_1A_v2.log`, `results/prod_2A.log`: run logs; `results/prod_*_manifest.json`: seed and source digest.

**Source digest.** The digest in the manifests was computed with four further files of the manuscript's code folder
present under `code/` (`check_honest_frontier.py`, `check_moment_design.py`, `verify_label_bias.py` and a
certificate JSON), which Studies 1A and 2A do not use and which are not included here, and before comment-only edits
to `stats_mc.py` and `two_aux_rules.py`. A rerun from this folder therefore reports a different digest for the same
numerical code; use a new `--output` directory.

Approximate cost per draw of the new rules alone (one BLAS thread, from `results/tests.log`): 1A rules 0.05–0.12 µs,
mixture priors about 10.3 µs; 2A screened union 1.2 µs, hull 11.8 µs, hybrid 12.4 µs.

## Known gaps and limits

- A simulation, not a proof. The hull, the screened union and the hybrid have no written or reviewed proof of
  honesty. The gated rule's own guarantee is the subject of result 1.
- The external comparators are analogues built for this test (see "Methods"), with the source limits stated there.
- One bias direction, known covariance (identity in 1A, the worked Γ in 2A), n = 1.
- Monte Carlo error: the standard error of a coverage near .95 is about .001 at 50,000 draws and .0015 at 20,000;
  the smallest of 21 or 51 estimates is biased downward. A method with exact level has cell minima below the level by
  chance (for example .9455 and .9452 for the trusted ball and the label-revealed ball in 2A at 95%).
- "Smaller" for the hybrid means a smaller covered-draw quantile and a smaller median in each cell, not a smaller
  ball on every draw.
- The solver warning "Solution may be inaccurate" appears 10 times in the 1A log and 144 times in the 2A log (a
  lower bound on affected draws); it concerns the manuscript's rules only, the new rules use no conic solver. One such
  warning also appears in an existing test, whose assertions pass.
- The label-selection flags of the manuscript's 2A rule in the output were not analysed.
- `test_item2.py` imports `rule_family.py` from `../item1_rule/`, so it needs the files of result 1.

## How to run

From this folder:

```bash
OPENBLAS_NUM_THREADS=1 python -m unittest -v test_balls test_item2   # 17 tests, about 30 s; needs ../item1_rule/
python run_all_simulations.py --fast --parts 1A 2A --workers 8        # smoke design, results/fast
python -I same_draws.py ../../../simulations out_repo.npz 25 .05 2.75
python -I same_draws.py . out_here.npz 25 .05 2.75                    # compare the two .npz files
python -I spot_2A.py . 200000                                         # results/prod_2A_spot.txt, about 15 s
python -I certified_bigM.py . 2.75 10                                 # 10 x 100,000 fresh draws, several minutes
```

After a production run (commands above):

```bash
python -I summarize_1A.py results/prod_1A_v2
python -I summarize_2A.py results/prod_2A
python -I analyze_2A.py results/prod_2A
python -I cell_table.py results/prod_1A_v2 1A results/prod_1A_v2_cells.csv
python -I cell_table.py results/prod_2A 2A results/prod_2A_cells.csv
```

`render.py` works as in the repository suite (`../../../simulations/README.md`).

## Files

| File | Content |
|---|---|
| `single_rules.py`, `two_aux_rules.py` | The new rules. |
| `grid_calibration.json` | Snapshot of result 1's calibration grid. |
| `design.py`, `studies.py`, `stats_mc.py`, `run_all_simulations.py`, `render.py`, `theory.py`, `code/` | The suite, changed as listed above. |
| `test_balls.py`, `test_item2.py` | Tests. |
| `summarize_1A.py`, `summarize_2A.py`, `analyze_2A.py`, `cell_table.py` | Summaries of the per-setting JSON output. |
| `spot_2A.py` | Two summaries of the 2A comparators' radius on fresh draws. |
| `same_draws.py` | Saves the manuscript's 1A arrays for one batch from a given code folder (common-draws check). |
| `certified_bigM.py` | Coverage and small-ball probability of `gated_stein_certified` on many fresh draws, for comparison with result 1's quadrature (output not recorded here). |
| `results/` | Production tables, summaries, logs and manifests; smoke and test logs. |
| `../../check_hull.py`, `../../check_hybrid.py` | Independent grid-based implementations of the hull and the hybrid, source of the reference widths. |

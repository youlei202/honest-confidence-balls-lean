# Real-data experiments: what worked and what did not

Experiments of 10 Dec 2026 that apply the rules of the strengthening analysis to public data. The nominal level
is 95% throughout. Nothing here changes the Lean development or the manuscript.

**Summary.** On four fixed data frames with known covariances and an auxiliary sample 20 times the trusted
sample, the one-auxiliary rule sometimes reported a ball with 66–74% of the trusted radius. The chance of a
smaller ball that also covers fell with the bias: from 92.7% to 53.0% for the galaxy data and from 74.5% to 3.8%
for corrected air sensors; raw sensors gave no smaller ball at all. In the 33 eligible known-covariance settings
the rule's coverage was not found below its level. With estimated covariances only 4 of 36 settings passed the baseline check, so no comparison was possible
there. In the vaccine comparison with two auxiliary surveys, the screened union and the hybrid (which has no
proof of honesty) reported a small ball that missed all five benchmark scenarios; in the matching simulation,
with one survey's bias held fixed, coverage fell from 99.7% when the other survey was unbiased to 2.1% when it
kept 10% of its estimated bias.

## The rule and the design of the experiments

The rule (results 1 and 2 of the overview) uses a trusted estimate X and one auxiliary estimate Y.

- **Inner branch.** If X and Y agree (‖Y − X‖² below a gate), it reports a small ball around a weighted average.
- **Outer branch.** Otherwise it reports a ball with the trusted radius whose centre is moved slightly towards Y.
  This is not the trusted ball itself: the centre differs.

Full-scale experiments (four datasets):

- Each dataset is a fixed frame in which every unit has both measurements. The truth is the frame mean of the
  trusted measurement in each of d groups; the auxiliary target is the frame mean of the other measurement.
- A trusted sample of size n and an independent auxiliary sample of size m are drawn with replacement. **The
  pairing is not used.**
- "Bias" is the distance between the two targets in trusted standard errors. For a fixed frame it grows like √n.
- Balls are Euclidean in standardised coordinates, so they are ellipsoids in the original units.
- n = 500, 1000, 2000, 5000; m = 20n (primary) and m = n; 100,000 resamples per cell.
- A cell counts as eligible if the trusted ball alone covers at least 94.5% under resampling. This screens out
  cells where the Gaussian approximation itself fails.

Vaccine experiments (parts 1–3): three separate surveys matched by date, compared with an administrative
benchmark. The surveys' reported standard errors are taken as fixed, their independence is not verified, and the
benchmark is itself uncertain (five benchmark scenarios from −10% to +10% are carried along).

## Positive results

Known covariances, m = 20n. Each range runs from the smallest to the largest n shown.

| Frame (trusted / auxiliary) | d | Inner radius ÷ trusted radius | Bias | Small ball reported | Small ball **and** covered | Coverage of the rule |
|---|---:|---:|---|---|---|---|
| Cholesterol, two laboratory methods | 12 | .717 | .21 → .67 | 95.4% → 94.3% | 95.0% → 93.8% | 99.5% → 99.3% |
| Census insurance, reported / predicted | 10 | .736 | .47 → 1.49 | 95.0% → 88.5% | 94.5% → 87.3% | 99.3% → 98.5% |
| Galaxy shape, human / model score | 20 | .664 | 1.06 → 3.35 | 92.9% → 55.6% | 92.7% → 53.0% | 99.8% → 97.4% |
| Air sensors after correction, n ≥ 1000 | 10 | .738 | 2.2 → 4.9 | 76.0% → 7.1% | 74.5% → 3.8% | 98.0% → 95.5% |
| Air sensors, raw, n ≥ 1000 | 10 | .762 | 26 → 58 | 0 | 0 | 94.8% → 95.0% |

The trusted ball alone covers 94.6–95.1% in these cells. The two sensor rows start at n = 1000 because the n = 500
cells are not eligible (trusted coverage 94.4%).

Figures: [census](fullscale_one_aux/census.png) · [sensors](fullscale_one_aux/sensors.png) ·
[cholesterol](fullscale_one_aux_2/cholesterol.png) · [galaxy](fullscale_one_aux_2/galaxy.png) ·
[vaccine surveys, one auxiliary](part1_one_aux/real_protection.png) ·
[vaccine surveys, two auxiliaries](part2_two_aux/real_balls.png) ·
[tolerance curve](part3_tolerance/semi-synthetic_tolerance.png)

1. **A gain where the auxiliary source is close to the truth.** For cholesterol, census and galaxy frames the
   rule reports the inner ball (66–74% of the trusted radius) in most resamples.
2. **Coverage was not found below the level in any eligible cell.** In all 33 eligible known-covariance cells the
   rule's coverage estimate is at least that of the trusted ball on the same resamples, and none is below 95% by
   more than three Monte Carlo standard errors. The lowest is raw sensors at n = 1000: 94.83% ± .07.
3. **The gain fades as the bias grows.** Corrected sensors: the inner ball is reported in 76.0% of resamples at a
   bias of 2.2 and in 7.1% at 4.9; the mean radius ratio rises from .80 to .98.
4. **With a badly biased source no small ball is reported.** Raw sensors: zero inner reports in each of the three
   eligible cells. Vaccine surveys (the two auxiliary surveys differ from the trusted one by 10.7 and 20.2
   standard errors): the outer branch in all four configurations.
5. **Borrowing without a guarantee fails on the same frames.** Precision pooling covers 73.7% → 0 on the census
   frame and 11 of 100,000 resamples or fewer on the galaxy frame. In simulations at the vaccine geometry, the
   smallest coverage over the bias grid is between 0 and 52% for pooling, test-then-pool, a bias-tolerance region
   and two robust mixture priors (at most 21% in the two full-period configurations; the tolerance region was
   tested beyond the bias range it is designed for).
6. **A smaller gain with equal sample sizes.** At m = n the inner radius ratio is .746 (galaxy), .854
   (cholesterol), .855 (census) and .869 (corrected sensors).
7. **Agreement with the Gaussian calculation.** In eligible cells, resampling and the Gaussian prediction differ
   by at most .43 percentage point for coverage and .69 for "small and covered". With 100,000 resamples such gaps
   are several Monte Carlo standard errors, so they are detectable even though small.
8. **The rule extends to unequal standard errors.** At the vaccine geometry and zero bias (a calculation in the
   model, not a real-data result) the inner radius ratio is .734 (d = 11) and .792 (d = 8), with probability .960
   and .964 of a small ball that covers.

The three frames with d = 10, 12, 20 have different geometry, so the smaller ratio at d = 20 is consistent with
theory but is not evidence of a trend in dimension.

## Negative results

1. **Two auxiliaries on the vaccine data: a small ball that misses the benchmark** (8 waves, auxiliary surveys A
   and B).
   - The screened union and the hybrid (no proof of honesty) reject A, keep B, and report radius 1.007 against
     3.957 for the trusted comparator. Their ball contains none of the five benchmark scenarios. The exact-pivot
     hull (radius 5.37) also contains none.
   - Matching simulation, benchmark taken as the truth: A keeps its full estimated bias (21.3 standard errors)
     throughout and B keeps a fraction λ of its estimated bias (13.6). Coverage of the screened union and the
     hybrid is 99.7% at λ = 0, 80.2% at λ = .05, 2.1% at λ = .10 and 0 of 100,000 at λ = 1. Only λ = 0 is inside
     the rules' model (at least one unbiased auxiliary); there they work.
   - With both auxiliaries shifted by 2 standard errors (three shift directions, 250,000 draws each): the
     screened union covers in at most 21 draws and the hybrid in none. The manuscript's rule, which does not use
     the auxiliaries at this dimension, covers in 99.98%.
   - Consequence: these rules must not be shown as a success on these data. A two-auxiliary rule with an explicit
     bias tolerance was not tested here.
2. **The manuscript's two-auxiliary rule gives a wider ball than the trusted one at d = 8.** It makes no label test
   in this dimension, keeps the trusted centre and reports radius 5.42 (1.37 times the trusted comparator). It
   does contain the baseline benchmark and both upward scenarios.
3. **Estimated covariances: the baseline itself fails, so no comparison is possible.** With plug-in covariances
   the trusted chi-square ball covers 91.8–94.7% (census), 92.0–94.7% (cholesterol), 80.6–93.6% (sensors) and
   59.8–92.7% (galaxy). Only 4 of 36 cells are eligible (census and cholesterol at n = 5000), and even those are
   below 95%. For the galaxy frame at n = 500, 23.6% of resamples give a singular covariance estimate; they are
   counted as misses (coverage is 78.3% among the others). A usable version needs a radius that accounts for the
   estimated covariance.
4. **One auxiliary on the vaccine data: no gain, and the outer ball can miss.** All four configurations took the
   outer branch. Neither full-period ball contains the baseline benchmark; for survey A the trusted comparator
   ball does contain it and the rule's ball, whose centre is shifted, does not (by .09 standard errors; the
   decision can reverse within the rounding of the published estimates). Both early-period balls contain it. One
   realisation cannot show coverage either way.
5. **The trusted survey is itself far from the benchmark in the two-auxiliary comparison.** Over 8 waves the
   trusted comparator ball (radius 3.96) does not contain the baseline benchmark (distance 4.33, between 3.32
   and 5.44 within rounding); it does at +5%. A miss does not prove which side is biased.
6. **The guaranteed gain shrinks quickly once a bias has to be allowed.** Require 95% probability of "small and
   covered" for every bias up to a tolerance ε (in standard errors), with coverage at every bias. For the
   one-auxiliary rules studied, the guaranteed radius ratio at ε = 0 / 3 / 10 / 20 is .771 / .889 / .984 / .999
   (survey B, d = 8) and .718 / .837 / .970 / .995 (survey A, d = 11). The two surveys sit at 13.6 and 22.7
   standard errors from the benchmark. These are numerical results for particular rules; they do not show that
   no better rule exists.
7. **"Small and covered" is calibrated at zero bias only.** At the biases of the first three frames its frequency
   is between 53.0% and 95.0%. For a fixed frame the bias in standard errors grows like √n, so a larger trusted
   sample reduces this frequency.

## Limits of the evidence

- **Honesty at d = 10, 12, 20 is numerical.** The rules were calibrated by quadrature and checked by simulation;
  there is no outward-rounded certificate as for d = 25 in result 1.
- **Buffered radii in the vaccine parts.** The pass rule fixed in advance for parts 1–3 required every simulated
  lower confidence limit to reach 95%, which is unduly strict for an exactly calibrated rule. The outer radius was
  therefore enlarged: by 0.9–1.3% in part 1, by about 0.5% in part 3, and the trusted comparator in part 2
  is a 95.25% ball (radius 3.957; the ordinary 95% radius is 3.938). The full-scale runs use the exact trusted
  radius.
- **The lower bounds on the radius ratio quoted in the reports** (.678 and .703 in part 1) are derivations given
  in the reports. Their numerical values were recomputed; the derivations have not been read by a second reader.
- **Pairing unused.** In the four frames every unit has both measurements. Methods that use the pairing
  (prediction-powered inference and relatives) address a different problem and can correct the auxiliary
  measurement directly; a paper would have to say why the unpaired setting is the one of interest.
- **Two favourable choices.** For the galaxy frame the score range and grouping were chosen with the bias in
  view, and its n = 500 cell is at the edge of eligibility (94.60% ± .07; 94.45% ± .11 in the independent check).
  The sensor correction formula was partly fitted on the same collection.
- **No success with several auxiliaries on real data.** A six-sample survey benchmarking dataset is available
  under its provider's terms but was not used in these experiments and is not redistributed.
- **Independent checks cover selected results.** The check files recompute, with separate code and from the
  source data, the frame geometry and bias lengths, eleven of the known-covariance m = 20n cells (10,000–40,000
  resamples each), and selected numbers of parts 1–3. They use the calibrations printed in the reports; the
  calibration search, the estimated-covariance arm and the m = n cells were not redone. The checks of part 3 at ε = 3 and 10
  were done separately and have no script here.
- Two numbers in `part3_tolerance/REPORT.md` should not be quoted: the loss of the guarantee at a bias of .265
  reflects the calibration slack, and the crossings at 22.15 and 30.47 are gains of a few parts per million.

## What is here

| Folder or file | Content | Checked in |
|---|---|---|
| `part1_one_aux/` | One auxiliary on the vaccine surveys: in-model checks, observed balls, comparators | `part1_CHECKS.md` |
| `part2_two_aux/` | Two auxiliaries on the vaccine surveys | `part2_CHECKS.md` |
| `part3_tolerance/` | Guaranteed radius against bias tolerance | `part3_CHECKS.md` |
| `fullscale_one_aux/` | Census and sensor frames | `fullscale_CHECKS.md`, first section |
| `fullscale_one_aux_2/` | Cholesterol and galaxy frames | `fullscale_CHECKS.md`, second section |
| `check_*.py`, `check_*.log`, `*_CHECKS.md` | Independent recomputation of selected numbers; `check_source_survey_1.py` and `check_source_survey_2.py` recompute the bias figures of the two data-source surveys | |
| `DATA_SOURCES.md` | Where the data came from, with checksums | |
| `prepare_vaccine.py` | Builds the prepared vaccine table (see `DATA_SOURCES.md`) | |

Each `REPORT.md` is the account written with its experiment, unchanged except that local paths were made relative,
one table of estimates by date was removed from `part2_two_aux/REPORT.md`, and a few links were redirected to
files under their present names.

**Not included:** the downloaded data; compiled helpers; PDF copies of the figures; two large intermediate
tables of part 3; and every table that gives survey estimates or their standard errors wave by wave. Links to
these inside the reports do not resolve, and hash lists inside the folders refer to the files of the original
run.

## Running

The folder is not self-contained, and the runs were not rehearsed from a clean copy of this branch.

- Parts 1–3 import the rule code of results 1 and 2 (`strengthening/work/item1_rule/` and
  `strengthening/work/item2_sim/`, on the branches of the corresponding pull requests) and need the prepared
  vaccine table, which is not included; `DATA_SOURCES.md` says how to rebuild it.
- The two full-scale runs need the source files of `DATA_SOURCES.md`. Their last step checks that every link of
  the regenerated report exists and will stop on links to files of result 1 unless that branch is present.
- Python 3.10 with numpy 2.2.6, scipy 1.15.3, matplotlib 3.9.2 and Pillow; cvxpy 1.7.5 for part 2; a C++17
  compiler for the helpers. Entry points are `run.sh` (`run_all.sh` in part 2).
- Each check script takes the data files as arguments; its first lines give the usage.

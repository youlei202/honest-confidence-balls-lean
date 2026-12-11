# Strengthening analysis: additional results offered for discussion

Additional results on the manuscript, offered for discussion (8–12 Dec 2026). One branch, `strengthening/lean-results`,
adds four Lean modules; nothing else changes the Lean development or the existing `simulations/` folder. Every item
states how far it has been checked; simulation evidence, numerical computation, and proofs read by an independent
second reader are kept apart on purpose. The nine branches can be read independently; paths between items resolve
once the corresponding branches are merged, and the real-data scripts need the code of results 1 and 2.

| Branch | Content |
|---|---|
| `strengthening/overview` | this file |
| `strengthening/item1-one-auxiliary-rule` | result 1 |
| `strengthening/item2-simulations` | result 2 |
| `strengthening/items3-5-proofs` | results 3–5 |
| `strengthening/window-threshold` | result 6 |
| `strengthening/table1-correction` | result 7 |
| `strengthening/cubic-sample-size` | result 8 |
| `strengthening/real-data` | real-data experiments |
| `strengthening/lean-results` | Lean formalisation of results 5 and 7 |

## Results

| # | Result | Where | Standing |
|---|---|---|---|
| 1 | **A finite-sample rule for one auxiliary study with a proof of honesty** (d = 25, 95%, n = 1). Pooled centre with squared radius 24.5 when the two studies agree, otherwise the exact 95% trusted radius about a positive-part Stein point. Never larger than the trusted ball. Coverage is at least .95 at every bias; the infimum .95 is approached at large bias, and the only interior dip is a numerical local minimum .9529 near bias length 6.36. Radius ratio at zero bias .807 against a lower bound .789. Calibrated rules of the same family on a grid: ratio .78–.94 for d = 10, 25, 50 (.76 at d = 100, 95%) | `work/item1_rule/` (`certificate/`, `lower_bound.md`, `independent_check.md`) | Coverage certificate (≥ .9510 on [0, 11.74]) and tail proof; recomputed independently by quadrature. The (d, δ) grid is numerical only: one rule family, computed once, no certificates. At d = 5 the search found no gain at 99% and 99.9%; the 95% candidate (ratio .971) misses the zero-bias joint constraint by 8e-6 and is **not** claimed |
| 2 | **Simulations on common draws.** One auxiliary (252 settings): the new rule's estimated coverage is consistent with its level; test-then-pool, a bias-tolerance region and two robust mixture priors each fall below the level somewhere on the bias grid at every one of the 12 (d, δ) pairs; at zero bias the manuscript's finite-sample rule reports a ball smaller than the trusted one with estimated probability .0008 at d = 25, 95% (0 at d ≤ 10; up to .20 at d = 50, 99.9%). Two auxiliaries (612 settings): estimated coverage of every method is consistent with its level; a hybrid of an exact-pivot hull and a screened union has a smaller empirical radius (the 1 − δ quantile among covered draws) than the manuscript's rule in 612 of 612 cells, ratio .42–.97 | `work/item2_sim/`, `check_hull.py`, `check_hybrid.py` | Simulation evidence only. **There is no reviewed proof of honesty for the hull, the union or the hybrid as implemented.** The external comparators are analogues built for this test, not transcriptions of the cited methods. One bias direction, one known covariance, n = 1 |
| 3 | **Width requirement at a fixed probability.** A lemma, a proposition and a corollary: with a fixed-probability (for example median) criterion in place of the manuscript's, the jump in width survives away from the switching point. No claim at the switching point | `work/item34_proofs/` (`proofs/item3_fixed_probability.*`, `proofs/shared_lemma.*`) | Written proofs; an independent line-by-line review (`review/`) finds all statements correct as written, with three editorial points; independent numerical checks (`checks/`). Not machine-checked |
| 4 | **Approximate reliability.** Two propositions, a lemma and a theorem: the jump persists when the scaled mean bias of the auxiliary study assumed reliable is bounded by a small ε instead of zero. An existence statement for all ε below some ε₀; no value of ε₀ | `work/item34_proofs/` (`proofs/item4_approx_reliability.*`) | Same as 3 |
| 5 | **Majority closed form.** For independent studies of equal precision (Γ = I) on a minimal q-of-K face, D_J(1) = 1/√(1+(2q−K)₊), with a complete proof and the missing classical references | `work/item5_majority/`, `check_majority_dim2.*`, `check_hull.py` | Proof checked by hand; numerical checks in dimensions 1 and 2. The closed form and its asymptotic minimax consequence are formalised in Lean on `strengthening/lean-results` |
| 6 | **A sharp threshold inside the contact window** (worked design, d/L → 1, bias length approaching the label's contact, z_n = L[1 − ρ(B_n)] − ½ log L with the exact d/L and a finite limit z). For a fixed squared cap strictly between the two heights F_i and M_i, the minimax joint failure behaves as C* e^z e^{−L}, with C* = 0.273602155… and threshold z_c = 1.296080216…, the same for both labels | `work/window/` | Two independent derivations agree on C* and z_c, and the constants were evaluated independently a third time. An independent line-by-line review accepts the architecture, finds gaps in two of six proof steps and lists **five lemmas still to be written**, including the transfer from confidence balls to the test. The 210 finite-sample brackets of the first derivation are checked by nobody but their author. Not a theorem ready for a paper |
| 7 | **Two table entries are off in the fifth decimal.** The left limits of the closed mixed height are 1.95155 and 2.02182, not 1.95153 and 2.02179 | `work/table1_correction/` | Three independent floating-point computations agree, one at 85 digits. Lean (`strengthening/lean-results`) proves that the two heights lie strictly inside (1.951545, 1.951555) and (2.021815, 2.021825): they round to 1.95155 and 2.02182, and the printed entries are excluded |
| 8 | **A cubic sample size for the strong Gaussian comparison.** With exponential moments, Lemma S30 and Corollary S31 of the supplement (the transfer of the contact limits to the original observations) hold under L³ = o(n) with supplied covariance and under L⁷ = o(n) with the manuscript's covariance pilot, instead of L⁹ = o(n). Same statistic and pilot; only the Fourier bound changes, split at M√L and r₀√N. L³ cannot be lowered for this comparison (Gaussian rows already force it under the prescribed smoothing; a skewed row forces it for any smoothing), and L⁷ is needed for this pilot. Polynomial moments not treated | `work/cubic_sample_size/` | An independent adversarial check of the first draft confirmed all four claims and found no counterexample; its corrections were adopted, and the additions were re-derived by hand but not checked independently again. Not machine-checked; the manuscript's theorem and the Lean hypotheses keep L⁹. Proposed text for the manuscript is included |

## Real-data experiments

Branch `strengthening/real-data`, folder `work/item7_realdata/`; its `README.md` lists positive results, negative
results and limits in full. Nominal level 95%.

- **Positive.** On four public datasets used as fixed frames (d = 10, 12, 20; known covariances; auxiliary sample
  20 times the trusted sample) the one-auxiliary rule reports a ball with 66–74% of the trusted radius in most
  resamples when the auxiliary source is close to the truth. In the 33 eligible settings its coverage is not found
  below its level. With a badly biased source (raw air sensors) it reports no small ball, while precision pooling
  on the same frames loses coverage.
- **Negative.** The gain fades as the bias grows (corrected air sensors: small ball in 76.0% of resamples at a
  bias of 2.2 standard errors, 7.1% at 4.9). On vaccine surveys with two auxiliaries, the screened union and the
  hybrid report a small ball that misses all five benchmark scenarios; in the matching simulation, with one
  survey's bias held fixed, their coverage falls from 99.7% to 80.2% and 2.1% when the other survey keeps 5% and
  10% of its estimated bias. With estimated covariances the trusted chi-square ball itself under-covers and no
  comparison is possible.
- **Limits.** Honesty at d = 10, 12, 20 is numerical, not certified. The datasets have paired measurements and the
  experiments do not use the pairing. The independent checks cover selected results. No data are included.

## Lean formalisation of results 5 and 7

Branch `strengthening/lean-results`: four modules under `ConfidenceBalls/` and a section in the repository's
`README.md`. `AnchoredFaces.majority_design_radius` proves the closed form of result 5 for every q, and
`majority_squeeze` the corresponding asymptotic minimax statement. `Worked.worked_left_limit_rounding` proves the
two enclosures quoted under result 7, which certify the corrected table values to five decimals. The proofs were
verified independently, including a rebuild, the axiom audit and a full replay; they pass the repository's own
checks.

## Not done

Rules for the many-auxiliary simulation studies; the 210 finite-sample brackets in `work/window/` (checked by
nobody but their author); a certified statement for every ε ≤ .01; Lean formalisation of results 1–4, 6 and 8; a
certificate for the one-auxiliary rule at dimensions other than 25; a radius that accounts for estimated
covariances; a two-auxiliary rule with an explicit bias tolerance; for result 8, the polynomial moment class and a
covariance pilot that might lower L⁷.

## Running the scripts

Local paths in scripts and logs were made relative to the repository root, so run from the root unless a folder's
own README says otherwise; some logs keep commands as they were run. The scripts used Python 3.10 with numpy 2.2.6,
scipy 1.15.3, mpmath 1.3.0, sympy 1.13.3 and cvxpy 1.7.5 (Clarabel).

| Result | Needs | Entry point |
|---|---|---|
| 1 | numpy, scipy; a C++17 compiler for the certificate | `work/item1_rule/README.md` |
| 2 | numpy, scipy, cvxpy; result 1's branch for one test | `work/item2_sim/README.md` |
| 3, 4 | numpy, scipy, mpmath, cvxpy | `work/item34_proofs/README.md` |
| 5 | numpy, scipy | `work/item5_majority/README.md` |
| 6 | numpy, scipy, mpmath, cvxpy; sympy for one script | `work/window/README.md` |
| 7 | numpy, scipy, mpmath | `work/table1_correction/README.md` |
| 8 | pdflatex; numpy, scipy for the numerical check | `work/cubic_sample_size/README.md` |
| Real data | numpy, scipy, matplotlib, cvxpy; a C++17 compiler; the branches of results 1 and 2; data to be downloaded | `work/item7_realdata/README.md` |

Scripts that refer to `paper-cb/` need the manuscript's own source and code, which are not in this repository.

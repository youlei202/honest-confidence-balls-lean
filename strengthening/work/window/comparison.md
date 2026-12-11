# Transition window: comparison of the two derivations and independent checks

This file compares the first derivation (`derivation/REPORT.md`) with the second, independent derivation
(`independent_derivation.md`), records the independent numerical checks (`checks/`), and summarises the line-by-line
review (`review/AUDIT.md`). The first derivation was obtained without the conjecture of
`independent_derivation.md`, Appendix A.6; the second was given the model, the known first-order theory and that
conjecture (marked unverified), but not the first derivation or its constant.

## The claim

Worked two-auxiliary design, `d/L -> 1`, `B_n -> B_i*(1)`, `z_n = L[1 - rho_{v,i}(B_n)] - (1/2) log L -> z`, with
`rho` taken at the exact `v = d/L`. For every fixed squared cap `u` strictly between the revealed height `F_i` and the
closed mixed height `M_i`,

    exp(L) * (minimax joint failure at cap u)  ->  C* exp(z),      C* = 0.273602155112103,  z_c = -log C* = 1.296080216393043.

So the separate squared width tends to `F_i` when `z < z_c`, to `M_i` when `z > z_c`, and at `z = z_c` every value of
`[F_i, M_i]` is a limit along some sequence. `C*` is the same for both labels. Heights: `F = .53574261, .74450162`,
`M = 1.95154879, 2.02182178`.

If the claim holds, it answers the sentence in the supplement that the finite criterion is used "without assigning
an explicit limiting height inside this window": there is no intermediate height; the window contains one sharp
threshold. It is not yet a finished theorem (see "Standing" at the end).

## Independent checks of the first derivation

| Piece | Check | Result |
|---|---|---|
| Contact data `B*`, `H*`, `b_0`, `t` for both labels | Independent script `checks/check_window_constants.py`: rates written from the supplement (lb:radial); contact found by constrained optimisation then Newton at 40 digits; written without reading `derivation/check_constants.py`. | `B* = 9.918426618331, 8.471989403158`; `b_0 = 6.519815019582, 7.632954169266`; `t = 1.002105657955` for both. Equal to the report in all printed digits. |
| Window centring constant | `1/(2 rho'(B*))` from the same rates | `4.8049853, 4.1042583`: the manuscript's `beta_1, beta_2`. |
| Second-order constants `A, Q, h, k, r, lambda, U, V` | Central finite differences of the rates at 40 digits (the first derivation used analytic Hessians and two tangent charts) | `r/k = 1.001881145533`; least-favourable variances `.023270142286, .031894353258`: equal to the report. |
| `C*`, `z_c` | From the above | `C* = 0.273602155112102897`, `z_c = 1.29608021639304293` for both labels (difference between labels `3e-23`). Equal to the report. |
| Leading form of the exact diagnostic-Gram density (report, proof step 1): `L^{3/2} v^{3/2} / (2 (2 pi)^{3/2} |H|^{3/2} sqrt(1 - theta^4)) exp(-L N)` | Exact density (Wishart density times the exact spherical integral by quadrature) at `d = L = 10^3 ... 10^6`, both labels, nominal and competing | `log(exact/claimed) = -9.3e-4, -9.3e-5, -9.3e-6, -9.3e-7`: relative error `0.93/L`. The prefactor is right. |
| Normalisation `L^{3/2} * L^{-2} = L^{-1/2}`, so local mass is `exp(-L) exp(z_n)` times the local integrals | By hand | Correct. |
| Local test (proof step 2): rejection mass `a exp(-c)`, acceptance mass `b' exp(tc) exp(-g^2 (k - h'V^{-1}h)/2)` | By hand (completing squares: `A + 2M = U`, `Q - 2tM = V`) and by direct two-dimensional numerical integration (`checks/check_window_constants.py`, part D) | Both equal `0.273602155112`; the acceptance mass does not depend on the nuisance shift `g` (`g = 0, .2, .5, 1`). |
| Least-favourable prior (proof step 2): centred normal on `g` with variance `lambda/(1 - k lambda)` | By hand: the mixture replaces `Q` by `Q - lambda hh'` with factor `sqrt(1 - k lambda)`; the Bayes boundary is the stated test; `det V (1 - k lambda) = det U`, so the Bayes risk equals `C*` | Correct. Minimax value of the local testing problem is `C* = a^{t/(1+t)} b'^{1/(1+t)}`. |
| Reduction of a ball rule to a test (proof step 5) | Read only, not line by line; the key inequality is `p w'S_i w + (1-p) w'S_f* w >= g(p S_i + (1-p) S_f*) > u`, so a small report whose weights fit the competitor must miss a true-face witness of density `exp(-(1-gamma)L)`, and every other small report misses under the competitor with conditional probability `1 - o(1)` | No gap found on this reading; the later line-by-line review found gaps (below). Sharpness of the constant depends on this step: with the reflection bound `1/2` in place of `1 - o(1)` the lower bound would be a smaller constant and the threshold would not be pinned. |
| Attainment (step 4) | Read: test, then a single-face honest ball at level `L + 2 log L` | Sound; uses the manuscript's single-face theorem. |
| Critical cluster set (step 6) | Read: continuity in `B` at fixed `(d, L)` and an intermediate-value argument | Plausible; the upper-semicontinuity step was not checked in detail here (the review accepts step 6). |
| Finite brackets (`derivation/brackets.csv`, 210 rows) | Not recomputed | Unreviewed. They agree with the limit only at very large `L` (`3e5` below the threshold, `1e10 - 1e12` just above it). |

All density and constant checks above were made at `d = L`. What they establish: every constant, the density
prefactor, and the solution of the local minimax *testing* problem, i.e. a statement about tests of the two labels from
the diagnostic Gram. They do not establish that the confidence-ball problem at an intermediate cap reduces to that
testing problem with no loss in the constant (step 5), the uniform Laplace patch (step 3), or the critical cluster set
(step 6).

## A near-miss value to recognise

If the competing length is fixed at its minimiser instead of being given the least-favourable prior (`lambda = 0`,
so `U = V = R`), the testing constant becomes `C*_0 = C* exp(-8.828e-7) = 0.2736019136`, threshold `1.2960810992`.
Computed from `r/k` and `t` above (no separate script): `log(C*_0/C*) = [t log(1 - x/t) + log(1 + x)]/(2(1 + t))` with
`x = r/k - 1`. It is a lower bound for `C*` and differs from it in the seventh digit. A derivation that returns
`0.2736019` has used the point competitor; one that returns `0.2736022` agrees with the first derivation. A derivation
that only says "a step" does not discriminate, because the conjecture shown to the second derivation already said
that.

## Sketch of the mechanism of step 5 (not a proof)

Write a small report's centre as the anchor plus `M a + u`, with `M` the observed differences and `u` orthogonal to
their span. Its squared loss is `w'Sw + 2 u.e + |u|^2`, where `S` is the Gram of the errors and `e` the error of the
all-study GLS combination. Under the competing state, given the diagnostic Gram: (i) the noise part of `e` has
squared length `s d/L`, concentrating because `d` is of order `L`, and its inner products with `M` and with any fixed
direction are `O(L^{-1/2})`; (ii) the bias direction's component inside the span of `M` concentrates at the
maximiser of the spherical tilt, and its component outside the span is uniformly distributed on a sphere of
dimension `d - 3` given the data, by rotation invariance about that span. So `S` concentrates at the single lift
`S_f*`, and `2 u.e + |u|^2 >= -(u.e)^2/|u|^2`, whose expectation is `O(1/d)`. A small report with
`w'S_f* w > u_cap + 2 eps` therefore misses with conditional probability tending to one; one with
`w'S_f* w <= u_cap + 2 eps` has `w'S_i w > u_cap + 4 eps` on a true-face witness whose density is
`exp(-(1-gamma)L)`, so a rule with failure `O(exp(-L))` can use it only on an exponentially small set. What this
sketch does not do: make the two concentration statements uniform over the growing local box and over all weights.
The review (below) explains why a fixed box suffices for the lower bound.

## The second derivation (`independent_derivation.md`)

The comparison below read Sections 0–2 of the second derivation in full and the rest by its headings and the passages
cited here. Its computation archive is not part of this repository and was never opened or run.

Its route is different: two scalar statistics `R = |W|^2` and `T = |V + lambda W|^2` of the whitened differences,
with `gamma = lambda^2 = 507/149`, instead of the three-coordinate Gram chart.

| Quantity | Second derivation | First derivation | Independent evaluation (`checks/`) |
|---|---|---|---|
| local testing constant | 0.273602155112102897 | 0.273602155112103 | 0.273602155112102897 |
| threshold | 1.296080216393042933 | 1.296080216393043 | 1.29608021639304293 |
| variance of the least-favourable normal prior on the competing length | .02327014228614, .03189435325833 | as the independent evaluation | .023270142286, .031894353258 |
| threshold with a point competitor (the near-miss above) | 1.2960810992105, "about 8.83e-7 too large" | not given | 1.2960810992 |
| contact `B*` | 9.918426618330944, 8.471989403157681 | same | 9.918426618331, 8.471989403158 |
| competing squared length | 6.519815019581782, 7.632954169266476 | same | 6.519815019582, 7.632954169266 |
| `1/(2 rho_B)` | 4.804985304, 4.104258281 | not given | 4.8049853, 4.1042583 |

So the discriminating check of the previous section passes: the second derivation lands on the mixture constant,
computes the point-competitor value separately and names the difference. Its density prefactor
`v^{3/2} / (2^{5/2} pi^{3/2} |H|^{3/2} sqrt(1 - m^4))` is the first derivation's `d_j` without the factor `1/|n|`, which
belongs to the change to the normal coordinate; `m` is the first derivation's `theta_j`. Its `K`, `z_*` and `V_i` are
`C*`, `z_c` and `M_i` here.

Shape: the same as the first derivation. Below the threshold the width tends to `F_i`, above it to the closed left
value; at the threshold every height of the closed interval is a limit along some sequence and the limit need not
exist. The second derivation's reason for the critical interval is different and short: at fixed finite `(d, L)` the
optimal radius is continuous in `B` (a total-variation bound in `B`, strict monotonicity in the cap), so intermediate
heights must occur, and the strict-side statements push them all to the threshold.

What the second derivation adds:
1. An exact upper test: accept the nominal label when `L T` is at least the `1 - q delta` quantile of the noncentral
   chi-square law with `d` degrees of freedom and noncentrality `L gamma R`. Given `W`, `L T` has exactly that law
   under every competing bias vector, so the competing error is exactly `q delta` at every finite `(d, L)`, with no
   local approximation and no truncation of the nuisance length. Nominal rejection is then
   `delta q^{-w} (K e^z)^{1+w} (1 + o(1))`.
2. Dependence on `d - L`: with `z` defined through the actual `v = d/L` there is no further bounded-`k` prefactor
   (`rho_v(B) = v rho_1(B/v)`; `d rho / dv = 1 - B* rho_B = -.0320975` at contact).
3. The critical boundary in the bias: `B*_i - (beta_i log L + c_i)/L` with `c_1 = 12.45529`, `c_2 = 10.63890`
   (`c_i = z_c / rho_B`; recomputed, see below).
4. The other case of the local problem (point competitor least favourable, quadratic boundary) with its constant;
   not needed for the worked design.

What it does not settle, in its own words: the confidence-ball transfer and the global Laplace localisation are
"proof sketches"; the finite-`L` checks are "exploratory, not certified"; the equality path `z_n = z_c` and
degenerate contacts are open. Its transfer sketch uses the same mechanism as step 5 of the first derivation and the
sketch above: strictly feasible same-label witnesses confine witness-violating reports to competing mass `o(delta)`;
every other capped report misses the competing typical lift with probability `1 - o(1)`, stated in integrated form.

Not verified from the second derivation: its interval certificate (its code is not in this repository), its finite-`L`
ratios at `z = 0` and `z = 2`, and the six references of its Section 7 (titles and DOIs as the derivation gives them;
none compared with a primary source, none to be cited from here). Its ratios of nominal rejection to `delta` at the
threshold (1.0472, 1.0266, 1.0149 at `L` = 50, 100, 200) were reproduced by the review (below), not here.

Recomputed from the data of `checks/check_window_constants.log` (no separate script): `gamma = C_if^2 / det C = 507/149`
exactly; `z_c / rho_B = 12.45529278564, 10.63889592107`; `1 - B* rho_B = -.03209749774695` for both labels.

Hypothesis shared by the two derivations: `z_n` is defined through the rate at the actual `v = d/L` (first
derivation: `v = d/L` in its setup, limit stated "whenever `v -> 1`", and "for `d = L + O(1)`, using the actual `v`
shifts the center by `O(1/L)` in squared length"; second derivation: explicit). With the rate at `v = 1`, a bounded
`d - L = k` moves `z` by `+.0321 k`. The density and constant checks above were at `d = L`.

At this point the statement and the constant rested on two independent derivations by different routes and an
independent numerical evaluation, agreeing to the 15 digits the first derivation prints and to 18 between the second
derivation and the independent evaluation. The proof of the transfer from balls to the test rested on the first
derivation's written argument and the second derivation's sketch, one mechanism, with no line-by-line reading of
either.

## The line-by-line review (`review/AUDIT.md`)

The review read the first derivation line by line, with the second derivation alongside, and wrote its own scripts
for what it recomputed (`review/recompute_mixed_heights.py`, `review/recompute_exact_test.py`).

**Its verdict.** The statement and the constant are sound and the first derivation's proof has the right, complete
architecture, but the text should not go into a paper verbatim. Step by step for the first derivation:

| Part | Verdict | What is missing |
|---|---|---|
| definitions of the constants (Sec. 3) | correct after a fix | the constants in the Step 1 density display must be taken at the moving `(v_n, B_n)`, as `derivation/upper.md` does, not at contact, unless `|v_n - 1| L^{1/5} -> 0` |
| heights `F_i < M_i` | correct | — |
| main statement | correct after a fix | it never displays `z_n`; it must define `z_n = L[1 - rho_{v,i}(B_n)] - (1/2) log L` with the exact `v = d/L`. With that, the proof covers every `v_n -> 1`, not only `d = L + O(1)` |
| equality of the constant across labels | correct | — (an exact isomorphism of the two diagnostic experiments at every `(d, L)`) |
| Step 1, local densities | correct after the same fix | moving constants |
| Step 2, local minimax test | correct | — |
| Step 3, test in the exact experiment | **gap** | the polynomial prefactor bound is invoked for all bounded competing lengths but proved only away from zero; a short uniform bound on the spherical integral closes it, or the second derivation's exact test removes the need |
| Step 4, attainable widths | correct | — (error budget followed; with finite balls only, a trusted fallback at level `delta/L^2`) |
| Step 5, transfer from balls to the test | **gap** | (i) order of quantifiers: the finite list of orbits (nominal, witness, finite prior on the competing length, the box) must be fixed before the invariance reduction; (ii) the uniform conditional concentration of the full Gram on fixed boxes is asserted in one clause, not written out; (iii) a two-line check that the mixture weight is strictly inside (0, 1) |
| Step 6, cluster set at the threshold | correct | — |

Points it settles that the checks above had left open:
- One witness suffices in Step 5 (convexity of the true-face slice); unbounded affine weights are controlled by a
  Loewner inequality, off-span centre offsets by `l^2 + 2 l xi >= -xi^2` with `E xi^2 <= S_00/(d - 2)`; and no
  concentration on a *growing* box is needed, because the lower bound may be taken on a fixed box first. This answers
  the limitation stated at the end of the sketch above.
- The statement needed is the integrated one; the pointwise one is false.
- The second derivation's transfer sketch is incomplete where the first derivation's text is not (it treats bounded
  centres only); the second derivation's exact test is complete on the competing side and its nominal asymptotic is a
  sketch. Its recommendation: the second derivation's exact test for the upper side, the first derivation's argument
  for the nominal integral and for the transfer.
- The 210 finite brackets are **still unchecked** (it read the formulas, not the rows); the limit theorem does not
  use them.

Five lemmas it says remain to be written, in order: (1) the moving-saddle local expansion with `z_n` defined through
the exact `v`; (2) the global upper test; (3) uniform conditional concentration of the full Gram on fixed boxes;
(4) the fixed-box, finite-orbit transfer; (5) finite-sample continuity and the cluster set along general `v_n -> 1`.

## Checks made after the review (`checks/check_mixed_height.log`, `checks/check_exact_test.log`)

1. *Closed mixed heights.* Independent computation from the supplement's lift formulas and the independent contact
   data of `checks/check_window_constants.py`: **1.9515487940** (mixture weight .49854805) and **2.0218217829**
   (.50582354). Review: 1.951548793956 and 2.021821782901; first derivation: 1.95154879 and 2.02182178. Sanity of the
   construction: the equal mixture of the two typical lifts reproduces the manuscript's witness values 1.80142861 and
   1.90179181, and the competing lift has cost 1.000000000000. A strictly feasible point (cost .99999998) already
   gives 1.9515487792 and 2.0218217711. So the manuscript's "Left limit" entries **1.95153 and 2.02179 are low in the
   fifth decimal; the five-decimal values are 1.95155 and 2.02182**. The caption calls these entries numerical
   evaluations, not certified bounds. Places: `main.tex` lines 297–299 (three entries), `supplement.tex` line 1438
   ("about 1.95153"). These floating-point evaluations are not interval-certified.
2. *The second derivation's exact test.* Monte Carlo, 200,000 draws in each of 8 settings (both labels, four pairs
   (d, L), arbitrary bias vectors of length 0 to 40): acceptance at nominal level .1 between .0991 and .1009 (s.e.
   .0007). The algebra (V and W uncorrelated and jointly normal, V centred on the competing face) was followed by hand.
3. *Missing definition.* A search of the first derivation finds no display of `z_n`; only the bracket table's
   `rho = 1 - (z + (1/2) log L)/L` at `d = L`. The gap is real.

Not checked here: the review's finite-`L` ratios for the second derivation's test (1.047159216, 1.026616773,
1.014905713, which agree with the second derivation's to 10 digits, by two quadratures of the review's own); its
85-digit residuals; its judgment that each missing piece is routine. The review's two scripts were not rerun.

## Standing

The threshold statement, with `z_n` defined through the exact `d/L`: derived twice independently (the second
derivation knew the conjectured shape but not the constant), constant evaluated independently a third time, proof
read line by line by an independent reviewer, who accepts the architecture and four of six steps and lists five
lemmas still to be written, including the transfer from confidence balls to the test. **Not yet a theorem that can be
put in a paper**; no longer a claim resting on a single derivation. The 210 finite-sample brackets in `derivation/`
have been checked by nobody but their author.

## Two remarks for the manuscript

1. The result is a step, not a new height: this matches the conjectured two-valued limit
   (`independent_derivation.md`, Appendix A.6) and fixes the constant. `C*` is not the constant obtained by comparing
   only the minimising competing length; the nuisance length matters through `lambda > 0` (here `r/k = 1.0019`, so the
   effect on `C*` is small but not zero).
2. Convergence is slow. At `z = 1.30` (just above `z_c`) the brackets reach the mixed height only at `L = 10^{12}`; at
   `L = 20480` the threshold is located only between `z = 1.2` and `z = 2`. The statement is an asymptotic completion
   of the theorem, not a finite-sample guide; the finite criterion `lb:finite` remains the tool for moderate `L`.

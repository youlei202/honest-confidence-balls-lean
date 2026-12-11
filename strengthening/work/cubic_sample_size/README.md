# Result 8: a cubic sample size for the strong Gaussian comparison

The proofs are on paper and have not been machine-checked. Nothing in the Lean development or in `simulations/`
changes.

## What this is about

To transfer the Gaussian contact limits to the original observations, the supplement compares a smoothed sample
mean with a Gaussian observation. The comparison must hold with multiplicative error e^{o(1)} on the region that
matters at error e^{−L}. This is Lemma S30 (label `sup:strongcomparison`) and its Corollary S31 (label
`sup:rawat`); the main text uses them in Theorem `p:raw` ("For contact itself it suffices … that L⁹ = o(n)").
With exponential moments the lemma is proved under L⁹ = o(n). This folder proves weaker conditions, states how far
they go, and gives text that could be added to the manuscript.

## Positive results

1. **Supplied covariance: L³ = o(n) suffices** (note, Proposition 1 and Corollary 3a). The statistic, its smoothing
   variance v = (L/N)^{1/2} and the pilot are unchanged. Only the bound on the Fourier integral changes:
   - for ‖t‖ ≤ M√L the exact Gaussian main term is kept, and the cubic remainder is O(L^{3/2}/√N);
   - up to r₀√N a constant-factor Gaussian decay suffices, because the Gaussian mass beyond M√L beats the factor 2^p;
   - beyond r₀√N the smoothing alone suffices.

   The original proof carried a relative error over the whole region ‖t‖ ≤ (L/N)^{1/8}√N, which cost L⁹.
2. **Estimated covariance with the manuscript's pilot: L⁷ = o(n) suffices** (Corollary 3b). The pilot uses Θ(L⁶)
   rows, and moving the reference from sample size N to n costs O(L⁷/n).
3. **Corollary S31 follows without changes to its proof** (Corollary 5). It uses Lemma S30 only through its
   conclusion and the pilot accuracy o(1/L). Its structural inputs are kept: the pilot averaged over the known
   covariance symmetries, and the Gaussian contact results with their uniformity over nearby designs.
4. **The rows need no density or Fourier-decay condition.** Lattice-valued rows are covered. For comparison, the
   high-dimensional saddlepoint paper of Katsevich (arXiv:2510.21545) remarks that convergence to the uncorrected
   Gaussian density generically needs d³/n → 0, and its results assume a tilted Fourier bound.

## Negative results and limits

1. **L³ cannot be lowered for this comparison** (Proposition 6).
   - With the prescribed smoothing variance, Gaussian rows already force it: the smoothed marginal is N(0, 1+v), and
     its log density ratio on [√L, √L+1] stays above zero when L³/n does not tend to zero.
   - A smaller smoothing variance does not help: a centered exponential coordinate forces it for any v → 0, in a
     class that contains such a row (K ≥ 2 suffices, checked numerically over all directions).
   - This limits this statistic and this uncorrected reference. It is not a lower bound for the statistical
     conclusion of Corollary S31; a different statistic might do better.
2. **L⁷ is needed for this pilot and this reference** (Remark 4). With Gaussian rows and n ≍ L⁷, the Θ(L⁶) pilot
   rows alone make the lemma's inequality fail. Whether another pilot or a reference at sample size N lowers the
   power was not studied.
3. **The polynomial moment class is not treated.** It keeps L^{10+11/ν}.
4. **No theorem statement changes.** The manuscript's theorem and the Lean development keep L⁹ (the Lean hypotheses
   `L^9/n → 0` in `RawExpLimit.lean`, `RawRegistryPaper.lean` and the rate modules). The relaxed statement is not
   formalised.

## How far it has been checked

- **First draft: independent adversarial check.** All four claims were confirmed: Proposition 1 step by step
  including its constants, Corollaries 3 and 5, and Proposition 6 as then stated. Attempted counterexamples
  found nothing: dependent lattice rows with p ≍ L, rare large spikes, a skewed coordinate, and a covariance error
  just below 1/L.
- **Corrections from that check, all adopted in this version:**
  - the explicit i.i.d. and centering hypothesis;
  - Remark 4;
  - the structural inputs of Corollary 5;
  - a necessity proof that needs only L = o(n);
  - the one-sided wording of the proposed manuscript text.
- **These additions have not been checked independently again.** Each was re-derived by hand.
- **Numerical check.** `check_boundary_ratios.py` computes the boundary values of Remark 7 (log density ratios at
  n = L³, y = √L), with output in `check_boundary_ratios.log`. They approach 1/3, 5/6 and 1/2. At L = 10⁴ double
  precision is not enough.
- Not machine-checked.

## Files

| File | Content |
|---|---|
| `note_cubic_contact.tex`, `.pdf` | The proof (6 pages): Proposition 1, Corollaries 3 and 5, Remark 4, Proposition 6, Remark 7 |
| `snippets_for_manuscript.tex` | Proposed manuscript text: an unnumbered paragraph for the supplement after Corollary S31. For the main text there are two variants: (2a), the default, inserts one sentence; (2b) replaces the existing sentence and states the existing L⁹ claim as a one-sided bound |
| `check_boundary_ratios.py`, `.log` | Numerical check of the boundary values (numpy, scipy) |

The note compiles with `pdflatex note_cubic_contact.tex`. The snippets use the manuscript's own macros and labels
and are meant to be pasted into its source.

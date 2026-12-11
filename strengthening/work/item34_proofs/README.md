# Results 3 and 4: fixed-probability width and approximate reliability

Written proofs (standalone LaTeX with compiled PDFs) of seven numbered statements that extend the manuscript's
jump in width at a switching point. Manuscript labels and line numbers in the texts refer to the manuscript's
supplement, `supplement.tex`, which is not in this repository.

## Results

- **Shared lemma** — `proofs/shared_lemma.pdf`, Lemma S1: a lower bound on the radius of honest rules at a common
  diagnostic that needs only polynomially small mass of the small-report event on a shrinking diagnostic box (the
  form a fixed-probability criterion gives), and that also covers the enlarged model of result 4.
- **Result 3: width requirement at a fixed probability** — `proofs/item3_fixed_probability.pdf`, Proposition F1 and
  Corollary F2. The radius is required to be small with a fixed probability γ ∈ (0, 1) at the nominal state (for
  example a median criterion; also the joint event with coverage, and a bounded expected squared radius) instead of
  the manuscript's high-confidence width requirement; coverage at least 1 − e^{−L} is still required everywhere.
  Proposition F1: away from the switching length B̂ᵢ, the limiting squared width is
  Tᵢ(B), the larger of fixed-diagnostic versions of the manuscript's pure and mixed programmes F and M; convergence
  is uniform on compact sets that avoid B̂ᵢ, and one honest rule attains all the upper limits. B̂ᵢ, where the
  competing face's cost at the typical diagnostic reaches one, differs from the manuscript's contact Bᵢ*. Corollary F2, in the worked design
  (Γ of `eq:ms-example`, τ = 1): each label's curve has strictly separated one-sided limits at its switching length,
  and the width required under either label has a strict gap at the larger switch, so the jump in width survives. **No claim is made at the switching point itself** (no limiting median, expected width or
  optimal decision there).
- **Result 4: approximate reliability** — `proofs/item4_approx_reliability.pdf`, Propositions A1–A2, Lemma A3,
  Theorem A4. The auxiliary study assumed reliable may have a scaled mean bias up to ε instead of zero. A1 compares
  with the exact model through a Gaussian shift; A2 gives the variational profile away from the moved contact; A3
  shows continuity of the contact witnesses as ε → 0. Theorem A4, in the worked design (Γ of `eq:ms-example`, τ = 1): **there is ε₀ > 0** such that for every ε
  below ε₀ the one-sided limits at the moved contacts stay strictly separated, for each label and for the common
  bound.
  This is an **existence statement: no value or lower bound of ε₀ is given**, and nothing is claimed about the
  height exactly at a moved contact. The ε = .01 decimals in a remark are an illustration only, from an earlier
  floating-point calculation whose script is not included; no statement depends on them. A closing remark treats
  unpaired Gaussian studies of unequal size; the non-Gaussian unpaired case is not proved.

## Evidence and checks

- `proofs/STATUS.md`: status of each statement (proved in full, or proved given named manuscript results), every
  manuscript result used (label and line), the numerical evidence, the points most open to objection, and what
  remains open.
- `proofs/typical_gap.py` / `.log`: outward-rounded interval arithmetic (48 digits, `mpmath.iv`) for the strict
  inequalities of Corollary F2 (switching lengths in [1.6361619929, 1.6361619931] and [1.5121595260, 1.5121595262];
  left witnesses above .85825 and .90468; right pair bounds below .752).
- `proofs/typical_programmes.py` / `.log`: floating-point conic programmes (CVXPY with CLARABEL) for the four
  optimized heights shown in a table after Corollary F2 (.953187 → .524885, 1.095100 → .719569). These are
  estimates without error enclosure, and no statement rests on them.
- `review/AUDIT.md`: an independent line-by-line review of all seven statements and of every cited manuscript
  passage. Verdict: all seven statements correct as written; three editorial points (wording "orthogonal
  transformations" in S1, the source of the entries of C in F2, and stating the common-profile formula inside
  Proposition A2). Section 3 answers the five points listed in `proofs/STATUS.md`.
- `review/recompute_audit.py` / `.log`: the review's own recomputation, written without the scripts in `proofs/`:
  the F2 inequalities in 80-digit interval arithmetic and again in exact rational arithmetic, an independent
  floating-point check of the F2 height table, and a check that the A3 lifts agree with the manuscript's rank-one
  typical lifts at the exact contacts (equal-mixture losses 1.80142861 and 1.90179181).
- `checks/check_switch.py` / `.log`: an independent floating-point check of the closed form of the competing cost
  along the nominal diagonal (against direct minimisation, τ = 1 and τ = 0.6), of the two switching lengths and of
  the right-hand pair bounds.

## Limits

- Nothing here is machine-checked; the proofs have been read line by line once, by an independent reviewer.
- Result 3 makes no claim at the switching point. Result 4 is an existence statement for all ε below some ε₀, with
  no value of ε₀; the ε = .01 numbers are illustrations.
- All statements concern Gaussian studies with known covariance. Corollary F2 and Theorem A4 are proved for the
  worked design (Γ of `eq:ms-example`) at τ = 1 only; the worked-design numbers are specific to that Γ.
- The cited manuscript passages are identified by the SHA-256 of `supplement.tex` given in `proofs/STATUS.md`;
  the manuscript source is not in this repository.

## How to run

Python 3 with NumPy, SciPy, mpmath, and CVXPY with the CLARABEL solver (versions used: NumPy 2.2.6, SciPy 1.15.3,
CVXPY 1.7.5, CLARABEL 0.11.1, mpmath 1.3.0). Each script takes a few seconds.

    cd proofs && PYTHONDONTWRITEBYTECODE=1 python -B typical_gap.py          # compare with typical_gap.log
    cd proofs && PYTHONDONTWRITEBYTECODE=1 python -B typical_programmes.py   # compare with typical_programmes.log
    cd checks && PYTHONDONTWRITEBYTECODE=1 python -B check_switch.py         # compare with check_switch.log
    PYTHONDONTWRITEBYTECODE=1 python -B review/recompute_audit.py            # compare with review/recompute_audit.log

The first step of `recompute_audit.py` checks the SHA-256 of the manuscript's supplement at
`paper-cb/supplement.tex` relative to the working directory; when that file is absent (as in this repository) the
step is skipped and the remaining output agrees with the log. To rebuild a PDF, run `pdflatex` twice on its `.tex`
in `proofs/`.

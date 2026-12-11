# Proof and verification status

The three standalone texts give seven numbered statements. All have written proofs. The worked fixed-probability example has an outward-rounded strict-gap check. The approximate-reliability theorem gives existence of a positive tolerance, with no numerical lower bound on that tolerance. This file was written before the independent line-by-line review in [../review/AUDIT.md](../review/AUDIT.md), which found all seven statements correct as written, with three editorial points; nothing here is machine-checked.

| Text | Source | Compiled copy |
|---|---|---|
| Shared common-diagnostic converse | [shared_lemma.tex](shared_lemma.tex) | [3-page PDF](shared_lemma.pdf) |
| Fixed-probability and expected squared width | [item3_fixed_probability.tex](item3_fixed_probability.tex) | [5-page PDF](item3_fixed_probability.pdf) |
| Approximate reliability and moving contacts | [item4_approx_reliability.tex](item4_approx_reliability.tex) | [7-page PDF](item4_approx_reliability.pdf) |

The tags in the texts distinguish calculations proved in the text, named inputs from the supplement, outward-rounded computations, floating-point computations, and statements left open. A proof can use ordinary Gaussian identities, Stirling's formula and elementary convexity. The source dependencies specific to this project are listed below.

## Numbered statements

| Statement | Status | Inputs and scope |
|---|---|---|
| S1 · Polynomial small-report mass | **Proved given the fixed-column Wishart density estimate in `lem:ms-profile` and fixed-mean factor representation `cfg:noncentral`.** | The proof carries out the translation comparison, Haar averaging, reflection and common-box integration. It gives the density upper bound with its dimension power, the alternative density floors, the fixed-probability and exponential-probability criteria, and the uniformity over projected weights. The nominal box is centered on the moving expectation. |
| F1 · Fixed-probability widths | **Proved given S1, the exact-face cost, projection and finite calibration identified below.** | All fixed probabilities strictly between zero and one, including the joint-event interpretation. The same off-switch constant holds for the stated bounded-expectation minimax and the unrestricted expectation infimum. The upper rule has a deterministic ceiling. Compact uniformity follows by the sequential argument for bounded squared lengths separated from the switch. |
| F2 · Worked-design one-sided gaps | **Proved given F1, the exact radial and conditional-lift identities, and the outward-rounded witness calculation.** | Both left witnesses clear both right pair bounds. Interpolation proves the one-sided comparison at the boundary length. The common bound has a gap at the later switch. The four optimized height decimals have floating-point status only. |
| A1 · Shift comparison | **Finite inequalities proved in full; convergence proved given exact Theorem `th:labelbias`.** | Covers a tolerance that vanishes at any rate. The adjusted exponent rescales the dimension ratio, shell length squared and squared-radius units. |
| A2 · Enlarged off-contact variational profile | **Proved given S1 and the fixed-mean cost and pivot estimate in `th:allorbits`.** | Establishes upper attainment by one rule and the matching lower formula on both finite shells away from contact. It proves compactness, diagnostic projection, strictification at fixed shell, and the existence/description of both one-sided limits. This supplies the variational dependency for A4. |
| A3 · Continuity of a contact witness | **Proved given A2, the manuscript’s exact-contact uniqueness, unique competing length, and Gaussian tilt identity.** | Maximizing diagnostics and mean Grams have the required limits at zero tolerance. The selected typical full lifts are continuous through mean-rank loss. Common interpolation puts their loss inside the left branch. No continuity of an arbitrary optimizing latent Gram is assumed. |
| A4 · Qualitative persistence | **Proved given A2, A3 and the manuscript’s certified exact-design witness and contact ordering.** | For every sufficiently small tolerance, each label and the common bound at the later contact have a strict gap between the one-sided limits. No assumption of a new rank-one contact or an interval computation over positive tolerances is used. |

## Manuscript inputs

All references are to the manuscript's supplement, `supplement.tex` (not in this repository), identified by its SHA-256 `cab59c4d0083e290f5606ae57a7ca4d893dccc573218840a259cdb402e4b47b9`. Line spans below include proofs where those proofs supply the input.

| Label and line | Use |
|---|---|
| `th:gram` 256, setup 232–241, proof 269–296 | Affine loss, compact-fiber minimax and measurable selection. Its translation, reflection and integration argument is written out in S1 with the modified nominal mass assumption. |
| `eq:ms-profile` 677 and `lem:ms-profile` 686, definitions/derivation 671–700 | Exact-face cost, fixed-column Gaussian/Wishart density and compactness. For a tolerance bound S1 keeps the actual prescribed mean factor in the density integral. |
| `th:ms-front` 721, proof 733–755 and 760–768 | Marginal anchor bound, fixed-fiber rule and uniform finite pivot for the exact reliability faces. |
| `eq:ms-example` 806, lines 804–813 | The worked three-study covariance. |
| `cfg:noncentral` 892, lines 891–907; `th:allorbits` 909, proof 923–932 | Cost at a given mean Gram, joint convexity, continuity through rank loss, dual Gaussian tilt, optimizing factors and parameter-free fixed-mean pivot. The orbit theorem’s unrestricted-coverage conclusion is not applied to a restricted reliability model. |
| `sec:labelbias` 968, lines 979–1005; `lb:contact` 1010, lines 1008–1022; `lb:mixed` 1030, lines 1024–1036 | Three-study scaled notation, cumulant, diagnostic overlap, projection/lift and shell programs. |
| `th:labelbias` 1040 and `lb:curve` 1044, lines 1040–1058, 1060–1091 | Exact zero-tolerance off-contact limits and uniqueness of the exact contact diagnostic. Used for A1, A2's positivity input and A3. |
| `lb:radial` 1255, lines 1245–1270; `sec:labelbias`, lines 1640–1653 | Profiled rank-one length and the equality characterization of a cost-preserving lift. F2 states the argument for its typical diagnostic. |
| `cor:labels-shape` 1293, lines 1293–1305, 1366–1390; `cor:labels-jump` 1449, lines 1491–1508 | Ordering of exact-model contacts, construction of exact typical witnesses, GLS weights, residual variance and pair upper bounds. |
| `sup:perturb` 1765, proof of `sup:open` 1768, lines 1772–1781 | Rank-one typical lifts and the rational lower bound above 1.73 on their equal mixture at each **original high-confidence** contact. F2 uses its own witnesses at different contacts. |
| `th:raw` 2246, assumptions and statement 2233–2252 | Cited only to delimit the unequal-sample-size remark. The new results use known Gaussian covariance; no transfer theorem for separate non-Gaussian samples is claimed. |

## Numerical evidence

- **Computed with outward rounding.** [typical_gap.py](typical_gap.py) and [its output](typical_gap.log) enclose the two typical switching lengths in [1.6361619929, 1.6361619931] and [1.5121595260, 1.5121595262]. The shifted nominal witness costs less than .937. The resulting two left losses exceed .85825 and .90468. Each right pair cap is below .752. This is sufficient for F2.
- **Computed in floating point.** [typical_programmes.py](typical_programmes.py) and [its output](typical_programmes.log) give .95318671 → .52488511 and 1.09510015 → .71956910 by optimizing the nominal slice with a fixed competing lift. The CLARABEL runs returned no warnings. The optimized heights have no outward error enclosure here.
- **Computed in floating point, earlier.** The ε = .01 figures in the illustration remark of `item4_approx_reliability.tex` come from an earlier lift calculation whose script is not in this repository. They illustrate the distinction between a mixed witness and an optimal height. They were not recalculated and were not used to determine ε₀; no statement depends on them.

The two numerical scripts ran with NumPy 2.2.6, SciPy 1.15.3, CVXPY 1.7.5, CLARABEL 0.11.1 and mpmath 1.3.0. Run each from this directory with `PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 python -B` followed by its filename.

## Points most open to objection, highest risk first

Each point is answered in section 3 of [../review/AUDIT.md](../review/AUDIT.md).

1. **Moving left height (A3–A4).** Verify the identity of the limiting witness with the *specific* equal mixture in the exact rational bound. In particular check the cross-Gram order $QP'$, recoloring, the full top entry, and interpolation back inside the attainable branch. Upper semicontinuity of a maximum alone would give the wrong inequality here.
2. **Small nominal mass (S1, F1).** Check the direction of the nominal density bound in the fixed-probability case, its $L^{3/2}$ power for two differences, and the treatment of rotations and random actions. It is the reporting kernel that is reflected. Perpendicular target directions conditional on a bounded location prior need not be uniform.
3. **Identification of the enlarged profile (A2).** Check the two cost-preserving GLS extensions, separate witnesses for nominal and honesty constraints, the passage to the closed left value, and compactness with an unrestricted free-column length. The pure branch at contact must be handled even when another diagnostic maximizes it.
4. **Expectation and uniformity (F1).** Check that selection between the fiber and the trusted fallback has a joint error budget, that clipping preserves the limiting constant, and that bounded expectation is obtained by a deterministic ceiling. The uniformity is over compact shell sets separated from the switch, for each fixed γ.
5. **Numerical comparisons (F2).** Check the interval computation independently of the conic solve. An unshifted typical pair gives less than .58 at both of these contacts; substituting it for the shifted witness would break the proof of the stated comparison.

## Open

The height exactly at either type of new switch, a maximal or explicit uniform ε₀, persistence of an exact plateau and universal non-Gaussian unpaired transfer remain open here. None is needed for the seven statements above. No Lean proof and no independent rerun of a third-party certificate is claimed.

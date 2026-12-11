# Result 1: a finite-sample rule for one auxiliary study, with a proof of honesty (d = 25, 95%)

This README is the entry point for this folder. It states the result, the evidence, the checks, the limits, and how to
run the code. Proofs and details are in the files it links.

## Setting

A trusted study gives X ~ N(θ, I_d/n) and an auxiliary study gives Y ~ N(θ + b, I_d/n), independent. The target θ and
the bias b are unknown and unrestricted. A confidence ball C(X, Y) is *honest* at level 1 − δ if
P(θ ∈ C) ≥ 1 − δ for every θ and every b. The *trusted ball* is the ball about X with squared radius χ²_{d,1−δ}/n.
R(0) is the smallest radius that an honest procedure can achieve at zero bias with probability 1 − δ (jointly with
coverage); the exact definition is in [`lower_bound.md`](lower_bound.md), section 1. Units below are n = 1.

## The result

The rule (d = 25, δ = .05). Put T = ‖Y − X‖²/2.

- If T ≤ 39 (the two studies agree): report the ball with the pooled centre (2X + Y)/3 and squared radius 24.5.
- If T > 39: report the ball with centre Y + (1 − 17.66/(2T))(X − Y), a positive-part James–Stein point that shrinks
  X − Y towards 0, and squared radius exactly χ²_{25,.95} (≈ 37.6525), the trusted radius.

What is established:

1. **Honesty.** For every θ and b the rule covers θ with probability at least .95. The infimum over b is exactly .95;
   it is approached as ‖b‖ → ∞, where the rule returns the trusted-size ball about a point that tends to X. In floating
   point the coverage has a local minimum .9529 near ‖b‖ = 6.36; that is not the infimum. The proof is computer-assisted
   on bias lengths 0 ≤ ‖b‖ ≤ 11.74 (certified coverage ≥ .9510) and analytic beyond (tail proof).
2. **Never larger than the trusted ball.** Both reported squared radii (24.5 and χ²_{25,.95}) are at most the trusted one.
3. **Gain at zero bias.** At b = 0 the small ball is reported and covers θ with probability at least .9525909 > .95
   (closed-form union bound). Hence nR(0)² ≤ 24.5: the zero-bias radius is .8067 of the trusted radius.
4. **Near-optimality.** No honest procedure does better than nR(0)² > 23.427 ([`lower_bound.md`](lower_bound.md)),
   a radius ratio of .789. So 23.427 < nR(0)² ≤ 24.5; the rule is within 2.26% in radius of the optimum at zero bias.

The same proof covers the variant whose large squared radius is the exact .9501 quantile of χ²₂₅ (≈ 37.66148): its
coverage exceeds .9501 at every finite bias length.

Classical input: J. T. Hwang and G. Casella (1982), *Minimax confidence sets for the mean of a multivariate normal
distribution*, Annals of Statistics 10, 868–881, Theorem 3.1.

## Evidence

| Step | Where | Kind |
|---|---|---|
| Reference sphere: the ball of the trusted radius about the positive-part Stein point, used for every T, has coverage ≥ .95 (Hwang–Casella Theorem 3.1 applied conditionally on Y; a = 17.66 lies below the root a₀ at both levels) | [`certificate/README.md`](certificate/README.md), step 1; root enclosure in [`certificate/tables.log`](certificate/tables.log) | proof, with a theorem taken from the source; outward-rounded root test |
| Gate: the rule differs from the reference sphere only on {T ≤ 39}; T is noncentral χ²₂₅ with noncentrality ‖b‖²/2 | [`certificate/README.md`](certificate/README.md), step 2 | proof |
| Compact range 0 ≤ ‖b‖ ≤ 11.74: coverage ≥ .9510115053 | [`certificate/CERTIFICATE.md`](certificate/CERTIFICATE.md), [`certificate/CERTIFICATE.pdf`](certificate/CERTIFICATE.pdf), [`certificate/README.md`](certificate/README.md), step 3 | computer-assisted proof: outward-rounded decimal and integer arithmetic, 189 anchors, 3,007 grid points, a second-derivative bound between anchors and a total-variation allowance |
| Tail ‖b‖ ≥ 11.74: the reference sphere's excess coverage beats the gate probability | [`certificate/TAIL.md`](certificate/TAIL.md) | proof (expansion of the coverage in 1/ρ, Cauchy estimate, one outward-rounded reference value at 44/√2) |
| Zero-bias joint event ≥ .9525909 | [`independent_check.md`](independent_check.md), last section | closed-form union bound |
| Lower bound 23.427 | [`lower_bound.md`](lower_bound.md), sections 2–3 | proof (Gaussian prior on the bias and the Neyman–Pearson lemma) with a numerical instance |

## Checks

- **Independent check of the certificate and the tail proof** ([`independent_check.md`](independent_check.md)). A second
  reader, using a different method, read `cells.cpp`, `grid.py` and `capped.py` line by line, compared every entry of the certificate's input tables with SciPy
  ([`check_certificate_tables.log`](check_certificate_tables.log)), compared all 189 certified anchor bounds with an
  independent quadrature (all below it, by 6·10⁻⁵ to 7·10⁻⁴; [`check_certificate.py`](check_certificate.py),
  [`check_certificate.log`](check_certificate.log)), re-derived the tail proof by hand, and checked its constants
  numerically.
- **Two independent floating-point quadratures** of the coverage agree (minimum .9529048 at ‖b‖ = 6.3558 for the .9501
  variant; zero-bias joint probability .9533611): [`certificate/coverage_quadrature.txt`](certificate/coverage_quadrature.txt)
  and [`rule_family.py`](rule_family.py).
- **Reproducibility.** `certificate/run.sh` is deterministic; rerunning it reproduces `anchors.csv`, `grid.csv` and the
  three logs byte for byte. A build with undefined-behaviour checking reproduced every anchor.
- **Lower bound.** The argument was re-derived by hand by an independent reader. Its two strict inequalities were
  recomputed in double precision ([`check_bracket.py`](check_bracket.py), [`check_bracket.log`](check_bracket.log)).
  They agree to 15 decimal places with the stated exact-rational enclosures, and the margins are 1.3·10⁻⁶ and
  9.2·10⁻⁶. The program behind those enclosures is not included and has not been run or checked. Status of each
  item: [`lower_bound.md`](lower_bound.md), section 7.

## Limits

- **Conditional on a classical theorem.** The proof uses Hwang and Casella's Theorem 3.1 and the monotonicity of the
  coverage for ‖μ‖ > c established in its proof. Page references in [`certificate/README.md`](certificate/README.md)
  are to the authors' August 1981 manuscript, which is not redistributed here.
- **Computer-assisted.** The certificate assumes correct Python integer and `Fraction` arithmetic, the directed
  rounding of `decimal`/libmpdec and correctly rounded `exp`, `ln`, `sqrt` (widened by one unit in the last place), and
  correct 64-bit integer execution of the C++ code by the compiler and CPU. There is no formal verification. The
  independent reader checked the directed-rounding code in `tables.py` only through its outputs, not line by line.
- **Review depth.** Besides its author, the certificate and the tail proof have been checked by one independent
  reader. There has been no third reader.
- **Exact quantile needed.** The rule must use the exact .95 quantile. The decimal 37.652484 lies slightly below it
  (its χ²₂₅ probability is .9499999985), and with it the coverage eventually falls below .95 as ‖b‖ grows.
- **Which version each artifact covers.** The compact certificate uses the smaller decimal 37.652484 and therefore
  covers both exact quantiles. The tail proof treats both exact quantiles. `certificate/coverage_quadrature.txt` is the
  .9501 variant. The profile in [`grid_and_profile.md`](grid_and_profile.md) is the exact .95 rule.
- **The gain is at small bias only.** The small ball is reported and covers with probability ≥ .95 only for
  ‖b‖ ≤ .664, and it is reported with probability above one half only up to ‖b‖ = 5.449 (the profile table in
  [`grid_and_profile.md`](grid_and_profile.md)).
- **Not optimal within its family.** Numerically, 24.5 is not the smallest cap for rules of this kind. The calibration
  below (outer level .9501) finds 24.18 at d = 25, 95% (weight .32, gate 39.05, margin .01). That figure is not
  certified, and the lower bound 23.427 is not known to be attained.
- **The (d, δ) grid is numerical only.**
  [`calibrate_grid.py`](calibrate_grid.py) → [`grid_calibration.json`](grid_calibration.json),
  [`grid_calibration.log`](grid_calibration.log), summarised in [`grid_and_profile.md`](grid_and_profile.md).
  - It covers one rule family: centre X + w(Y − X) inside a gate, and outside it a positive-part Stein point at level
    1 − δ + δ/500, so the outer radius is up to 1.0002 times the trusted radius.
  - It was computed once, by one person, and has not been recomputed independently.
  - It uses double-precision quadrature. The minimum coverage is found by a grid scan with local refinement over a
    bounded range of ‖b‖, and the lower-bound column evaluates inequality (3) of `lower_bound.md` numerically. Nothing
    in the grid is certified.
  - Ratio of the zero-bias radius to the trusted radius (margin .01): .78–.94 for d = 10, 25, 50 at 95%, 99% and 99.9%,
    and .76 at d = 100, 95%.
  - At d = 5 no gain was found at 99% or 99.9%: the calibrated cap exceeds the trusted one (ratios 1.024 and 1.072).
  - At d = 5, 95% the margin-.01 candidate (ratio .971) has zero-bias joint probability .949992. That misses the .95
    constraint by 8·10⁻⁶, so no gain is claimed there; it would need recalibration with slack.
  - With margin .05, no feasible weight was found at d = 5 for 95% or 99.9%. The d = 5, 99% entry has minimum coverage
    .983479 < .99, so it fails the honesty constraint numerically, and its ratio is 1.144.

## Files

| File | Content |
|---|---|
| [`certificate/`](certificate/README.md) | proof of honesty ([`README.md`](certificate/README.md)), compact certificate ([`CERTIFICATE.md`](certificate/CERTIFICATE.md), [`CERTIFICATE.tex`](certificate/CERTIFICATE.tex), [`CERTIFICATE.pdf`](certificate/CERTIFICATE.pdf)), tail proof ([`TAIL.md`](certificate/TAIL.md)), certificate code (`tables.py`, `cells.cpp`, `grid.py`, `capped.py`, `run.sh`) with outputs (`anchors.csv`, `grid.csv`, `tables.log`, `certificate.log`, `capped.log`), and a floating-point quadrature (`coverage_quadrature.py`, `.txt`) |
| [`independent_check.md`](independent_check.md) | independent check of the certificate and the tail proof; zero-bias union bound |
| [`check_certificate.py`](check_certificate.py), [`check_certificate.log`](check_certificate.log) | independent quadrature against the certified anchors and grid; tail constants |
| [`check_certificate_tables.log`](check_certificate_tables.log) | comparison of the certificate's binary tables with SciPy (the comparison program was not kept) |
| [`lower_bound.md`](lower_bound.md) | lower bound for every (d, δ), its instance 23.427 at d = 25, fixed-δ second-order term, an earlier rule with a 99.9% fallback, and the status of each item |
| [`check_bracket.py`](check_bracket.py), [`check_bracket.log`](check_bracket.log) | double-precision check of the numbers in `lower_bound.md` |
| [`rule_family.py`](rule_family.py) | quadrature for the gated rule family (coverage and joint success) |
| [`calibrate_grid.py`](calibrate_grid.py), [`grid_calibration.json`](grid_calibration.json), [`grid_calibration.log`](grid_calibration.log) | numerical calibration on the (d, δ) grid |
| [`profile_table.py`](profile_table.py), [`grid_and_profile.md`](grid_and_profile.md) | summary of the grid and the coverage profile of the certified rule |

## How to run

The Python scripts need Python 3 with NumPy and SciPy. The certificate needs only the Python standard library and a
C++17 compiler (`g++`). From this folder:

    (cd certificate && ./run.sh)          # certificate, about 10 s; set PYTHON=... to choose the interpreter
    python certificate/coverage_quadrature.py > certificate/coverage_quadrature.txt
    python check_bracket.py > check_bracket.log          # about 20 s
    python profile_table.py > grid_and_profile.md        # a few seconds; reads grid_calibration.json
    python check_certificate.py > check_certificate.log  # under a minute
    python calibrate_grid.py grid_calibration.json 6 > grid_calibration.log   # long: 30 calibrations, 6 processes
    python -c "from scipy.stats import chi2; print(1 - chi2.sf(39, 25) - chi2.sf(44.1, 25))"   # union bound .9525909

`run.sh` regenerates the binary tables (`z.bin`, `r.bin`, `small.bin`, `large.bin`) and the compiled `cells`, which
are not stored in the repository.

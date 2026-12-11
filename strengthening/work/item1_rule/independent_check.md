# Independent check of the certificate and the tail proof

Rule (d = 25, n = 1): T = ‖Y − X‖²/2. If T ≤ 39: centre (2X + Y)/3, squared radius 24.5. Otherwise: centre
Y + (1 − 17.66/(2T))(X − Y), squared radius c². Two versions: c² = the .95 quantile of χ²₂₅ ("exactly capped": never
larger than the trusted ball) and c² = the .9501 quantile. The proof is in [`certificate/README.md`](certificate/README.md),
the compact certificate in [`certificate/CERTIFICATE.md`](certificate/CERTIFICATE.md) and the tail proof in
[`certificate/TAIL.md`](certificate/TAIL.md). This note records a check of all three by a second reader, using a
different method.

## What was checked, and how

| Piece | Check | Result |
|---|---|---|
| Hwang–Casella, Theorem 3.1 | read in the authors' August 1981 manuscript (p. 15; Table 3, p. 31; not redistributed here) | statement as used: fixed c², p ≥ 4, 0 < a ≤ a₀, a₀ the root of [(c + √(c² + a₀))/√a₀]^{p−3} e^{−c√a₀} = 1; Table 3 gives 17.67 at p = 25, α = .05 |
| Floating-point coverage (`certificate/coverage_quadrature.py`, computed without access to the other computations) | compared with a separate quadrature (`rule_family.py`) | identical to the digits available: minimum .9529048 at s = 6.3558; zero-bias small-and-covered .9533611; the .95 crossing of small-and-covered at s = .6637; gate probability one half at s = 5.4495 |
| Certificate inputs: `z.bin`, `r.bin`, `small.bin`, `large.bin` | every entry compared with SciPy (`check_certificate_tables.log`; the comparison program was not kept) | every entry is at or below the independent value; slack at most 2.3·10⁻¹⁰ for the two coverage tables, 1.7·10⁻⁸ for the Gaussian cell masses |
| Certificate logic: `cells.cpp`, `grid.py` | read line by line | the noncentrality bound, the branch handling at the gate, the integer scalings and the chord-minus-curvature step are correct; the final total-variation deduction is redundant (the curvature bound already holds between anchors) and harmless |
| Certificate output: 189 anchors | each compared with the independent quadrature (`check_certificate.py`, `check_certificate.log`) | every certified bound is below the independent value, by 6·10⁻⁵ to 7·10⁻⁴ |
| Tail proof: change of variables, Jacobian (1+t)^p/(1+2t), exponent, bounds on the complex disk, Cauchy estimate, averaging over the event {E₁ ≥ 0, ‖E‖ ≤ 8}, Chernoff bound for the gate | re-derived by hand | each step holds; the numerical slack is large (|J| < 33 where 64 is used; 4.5·10⁻⁹ where .9 is needed) |
| Tail constants | numerically (`check_certificate.log`) | K = 8.3876 in closed form and as the limit of (H − F)ρ² (8.387 at ρ = 1000); H(44/√2) = .95805 against the certified lower bound .95677; H is decreasing on the grid for ρ > c and ≥ .9995 on [0, c] |
| `capped.py` | read line by line | correct |

## What this establishes, and what it does not

- Both versions of the rule are honest at 95% for every bias, **given** (i) Hwang and Casella's Theorem 3.1 and its
  proof's monotonicity for ‖θ‖ > c, (ii) the compact certificate, (iii) the tail argument. So at d = 25, 95%:
  23.427 < nR(0)² ≤ 24.5 (lower bound: [`lower_bound.md`](lower_bound.md)), with a rule that is never larger than the
  trusted ball.
- The certificate is computer-assisted: it assumes correct integer and rational arithmetic and the stated rounding
  behaviour of the decimal library. The directed-rounding code inside `tables.py` was not checked line by line in this
  review, only its outputs.
- The certificate has been read by its author and by one independent reviewer, who used a different method. There has
  been no third reader.
- The decimal 37.652484 is slightly below the exact .95 quantile; the rule must be stated with the exact quantile.
- The gain is at zero bias: small-and-covered has probability ≥ .95 only for ‖b‖ ≤ .664, while the small ball is
  reported with probability above one half up to ‖b‖ = 5.449.

## The joint event at zero bias

The upper bound `nR(0)^2 <= 24.5` needs two things: the rule is honest (the certificate and tail proof above bound
*total* coverage), and at zero bias the event "small ball reported and it covers" has probability at least `.95`.
The certificate does not bound that joint event separately; `.953361` is a floating-point value from two independent
quadratures. A closed-form bound closes the point: at zero bias `|Y-X|^2/2` is chi-square with 25 degrees of freedom
and `(2X+Y)/3 - theta` is `N(0, (5/9) I)`, so by the union bound

    P(small and covered) >= 1 - P(chi2_25 > 39) - P(chi2_25 > 24.5 * 9/5 = 44.1) = 1 - .0368399 - .0105692 = .9525909 > .95.

Both tails are regularised incomplete gamma values (evaluated at 30 digits with mpmath and with SciPy; they agree to
all printed digits); the margin is `.0026`.

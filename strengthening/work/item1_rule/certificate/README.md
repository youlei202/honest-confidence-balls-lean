# Proof of honesty for the one-auxiliary rule in dimension 25

This folder holds the proof that the rule of result 1 is honest, its computer-assisted part (a coverage certificate on
bias lengths 0 to 11.74), the tail proof for larger bias lengths, and a floating-point computation of the coverage. The
result, the checks and the limits are summarised in the entry-point [README](../README.md); this file gives the proof.

Every statement is marked as one of: **proved here**; **computed in floating point**; **computed with outward
rounding**; **taken from a source** (quoted, with the page); **not established**.

## The rule and the claim

Dimension d = 25, n = 1. Observe independent X ~ N(θ, I_d) and Y ~ N(θ + b, I_d); θ and b are unknown and b is
arbitrary. Put T = ‖Y − X‖²/2.

- If T ≤ 39: report the ball with centre (2X + Y)/3 and squared radius 24.5.
- If T > 39: report the ball with centre Y + (1 − a/(2T))(X − Y), a = 17.66, and squared radius c².

Two versions are treated: c² = the exact .95 quantile of χ²₂₅ (the "exactly capped" rule: the large ball is the
trusted ball's size, so the report is never larger than the trusted ball) and c² = the exact .9501 quantile (about
37.66148). Write F for the corresponding level. The claim: for every θ and b, the reported ball contains θ with
probability at least F. The ball of squared radius χ²₂₅,.₉₅ about X is the "trusted ball". The printed decimal
37.652484 lies slightly below the exact .95 quantile, and the rule must be stated with the exact quantile (see the tail section below).

## Summary

**Proved here.** The rule is honest for every θ, b. With c² the .9501 quantile, coverage exceeds .9501 at every finite
s = ‖b‖ and tends to .9501 at infinity. With c² the exact .95 quantile, the corresponding statements hold with .95.
With the literal decimal 37.652484, coverage eventually falls below .95. The compact numerical certificate and the tail
argument have separate roles in these conclusions.

**Computed with outward rounding.** The compact lower bound is **0.9510115053** throughout [0, 11.74], even at the
literal smaller radius. The one-page statement records the implementation assumptions.
[Certificate](CERTIFICATE.pdf) · [Detailed certificate](CERTIFICATE.md) · [Grid of certified lower bounds](grid.csv) ·
[Tail proof](TAIL.md)

## The proof in three steps

The argument:

1. *Reference sphere.* Condition on Y. Then W = X − Y ~ N(μ, I) with μ = θ − Y, and the T > 39 branch reports the
   sphere of radius c about Y + (1 − a/‖W‖²)W, the James–Stein point for μ shifted by Y. Hwang and Casella's
   Theorem 3.1 (below): for fixed c² and p ≥ 4, with a₀ the unique solution of
   [(c + (c² + a₀)^{1/2})/√a₀]^{p−3} e^{−c√a₀} = 1, for all 0 < a ≤ a₀ the sphere of radius c centred at
   (1 − a/X′X)⁺X has higher coverage probability than the sphere centred at X. At c² = 37.66148, p = 25 the root is
   a₀ ≈ 17.66542, so a = 17.66 qualifies. Hence the sphere that uses the positive-part James–Stein centre for **every**
   T (the reference rule) has coverage ≥ F for all (θ, b). On T > 39 the positive part is inactive because
   2T > 78 > a.
2. *Gate.* The rule differs from the reference rule only on {T ≤ 39}, so its coverage is at least F − P(T ≤ 39).
   T ~ noncentral χ²₂₅ with noncentrality s²/2, which is stochastically increasing in s, and P(T ≤ 39) ≤ 10⁻⁴ for
   s ≥ 11.74. For F = .9501 this gives coverage ≥ .95 for s ≥ 11.74. For F = .95 the subtraction leaves no room; the
   tail then needs the quantitative excess bound of the tail section below.
3. *Compact range.* Coverage depends on (θ, b) only through s. For s, s′ the laws of the observations differ by a shift
   of one unit-variance Gaussian coordinate by |s − s′| after a rotation that leaves coverage unchanged, so
   |cov(s) − cov(s′)| ≤ 2Φ(|s − s′|/2) − 1 ≤ |s − s′|/√(2π). Rigorous lower bounds for cov at grid points of
   [0, 11.74], each exceeding .95 by more than this allowance, finish the proof. In double precision the minimum over
   [0, 12] is about .9529 near s ≈ 6.4, so the margin is about 2.9·10⁻³.

**Taken from a source.** Hwang and Casella, *Minimax Confidence Sets for the Mean of a Multivariate Normal
Distribution*, authors' manuscript dated August 1981 (published in Ann. Statist. 10 (1982) 868–881; the manuscript is
not redistributed here, and the page numbers below refer to it). On p. 15 Theorem 3.1 begins "For fixed $c^2$ and
$p\ge4$" and says the positive-part sphere "has higher coverage probability than the sphere centered at $X$." Its
parameter range is $0<a\le a_0$. Equation (3.1) is exactly the equation in step 1, including the exponent $p-3$ and the
factor $e^{-c\sqrt{a_0}}$. The subsequent remark about Table 3 concerns selected nominal levels. Theorem 2.1 on p. 7
covers $\|\mu\|\le c$, including equality, by inclusion. For $\|\mu\|>c$, pp. 15–18 prove the sign of the derivative;
p. 5 describes coverage as "decreasing" on this range.

**Proved here — step 1.** Given $Y$, $W=X-Y\sim N(\theta-Y,I)$. Use the **positive-part centre at every $T$** in the
reference rule, defining its value at $W=0$ by continuity. Coverage conditional on $Y$ is exactly the theorem's coverage
at $\mu=\theta-Y$. The multiplier agrees with the specified large branch on $2T>78>a$. Thus the unconditional reference
lower bound is $F$. A non-strict dominance inequality suffices. For $\|\mu\|\le c$, strictness in this application can
also be seen directly. The ordinary ball in observation space contains the origin, so shrinking preserves coverage. At
its far radial boundary the radius is $\|\mu\|+c>\sqrt a$. Shrinkage moves that point into the interior, adding an
open set of positive Gaussian mass just outside. For $\|\mu\|>c$, decrease to the usual limiting coverage also gives
dominance.

**Computed with outward rounding.** The exact .9501 quantile lies between 37.66147 and 37.66148. The logarithm of the
left side of equation (3.1) exceeds 0.006736 at 17.66. The root lies in $(17.66540,17.66544)$. The log expression
$22\,\mathrm{asinh}(c/\sqrt{a})-c\sqrt{a}$ is strictly decreasing in $a>0$. The log test is also positive for the exact
.95 quantile. [Scalar interval calculations](tables.log)

**Proved here — step 2.** On the complement of the gate the two decisions agree. Subtracting the entire gate
probability $G(s)$ from reference coverage bounds the switched coverage below. The normal difference gives
$T\sim\chi^2_{25}(s^2/2)$, and its Poisson mixture proves stochastic monotonicity. Consequently it suffices to bound
$G(11.74)$.

**Computed with outward rounding.** $0.00009818883763737094<G(11.74)<0.00009818883763737095$. Subtraction from .9501
proves the .95 tail bound for the .9501 version. That proof uses the exact .9501 quantile. [Gate enclosure](tables.log)

**Proved here — step 3.** Translation removes $\theta$. Applying the same orthogonal rotation to both observations and
the target preserves the gate, centres, radii and containment. We may therefore use $b=se_1,\ b'=s'e_1$. The joint laws
share the $X$ factor, and their $Y$ factors differ in just the axial $N(s,1)$ law. Integration of the other common
factors preserves total variation exactly. Splitting the two univariate densities at their midpoint gives
$2\Phi(|s-s'|/2)-1\le |s-s'|/\sqrt{2\pi}$. Coverage is the probability of a common event in observation space.
Nearest-grid distance is at most half the largest spacing, including at the endpoints. This proves the total-variation
bound of step 3.

**Proved here.** The three steps hold with the positive-part reference convention. What they need beyond the argument
above is a rigorous lower bound on the compact grid, and enclosures (not roundings) of the root, the gate probability
and the quantile. The interval calculations and the certificate supply those ingredients.

## The compact certificate

**Computed with outward rounding.** The least lower bound at the 189 directly integrated anchors is 0.9522718675.
Interpolation with the proved second-derivative bound gives at least 0.9517927553 at all 3,007 reported grid points,
including 11.74. Subtracting the full total-variation allowance of 0.00078125 gives **0.9510115053** for the continuum.
All cutoffs discard mass by assigning it zero coverage. The conditional CDF bounds use positive series, directed
arithmetic and exact fixed-point sums. The complete run, including the capped check, took approximately 10.34 seconds
serially. A second build with undefined-behaviour checking reproduced every anchor byte for byte.
[Run script](run.sh) · [Detailed certificate](CERTIFICATE.md) · [One-page statement](CERTIFICATE.pdf) ·
[Anchor bounds](anchors.csv) · [Fine grid](grid.csv) · [Run log](certificate.log)

**Not established.** The implementation trusts the execution of the compiler, CPU, Python integer and rational
arithmetic, and the stated libmpdec rounding contracts. No formal verification of those components was attempted.
SciPy is used only for the floating-point computation below and for cross-checks, never in the certificate.

## The tail: exact cap and rounded decimal

**Proved here.** The quantitative tail estimate comes from changing variables to the inverse positive-part shrinkage
map on a ball excluding the origin. It uses the monotonicity established using Hwang and Casella's (2.21), and supplies
a rate separately. For conditional mean norm $\rho\ge100000$, reference coverage is at least $F+3/\rho^2$, where $F$ is
the nominal level. The proof bounds the remainder in the analytic expansion at $1/\rho=0$ by Cauchy's estimate. A single
certified reference probability at $44/\sqrt2$ and monotonicity connect this to the compact certificate. For $s\ge22$
the *unconditional* excess is at least $0.9/(s+100008)^2$, which beats the exponentially small gate probability
throughout that range. For $11.74\le s\le22$ the excess exceeds $10^{-4}$. This closes the entire tail for both exact
quantiles. [Derivation, explicit constants and interval joins](TAIL.md)

**Computed with outward rounding.** The reference coverage at $44/\sqrt2$ exceeds 0.9567660062. At the literal squared
radius 37.652484 the ordinary Gaussian coverage lies in $(0.94999999851467907,0.94999999851467908)$.
[Reference bound](capped.log) · [Quantile tests](tables.log)

**Proved here.** The gate vanishes in probability and the large centre converges to $X$ in the sense that their
difference tends to zero in probability. Continuity of the trusted squared-error distribution gives the limiting
coverage $F$. Thus the distinction between the mathematical .95 quantile and the printed decimal changes the
uniform-coverage claim.

**Computed in floating point.** For the exact .95 quantile the compact minimum found is 0.952897613235 at
$s\approx6.35616$. For the literal rounded radius it is 0.952897613128 at essentially the same location.

## Floating-point computation of the coverage (.9501 version)

This computation is independent of the certificate and of the second quadrature used in
[`../check_certificate.py`](../check_certificate.py); the two quadratures agree (see
[`../independent_check.md`](../independent_check.md)).

**Computed in floating point.** For the .9501-quantile rule the minimum found on $[0,12]$ is **0.95290477444042 at
$s\approx6.3558444$**. At zero the joint probability of selecting the small ball and covering is **0.953361062210**, and
the selection probability is 0.963160092389. The largest $s$ for which the joint probability reaches .95 is
**0.6637238289**. The largest $s$ for which the selection probability reaches one half is **5.4494733572**. The
following entries are computed in floating point. The full table is spaced by 0.05 through 12.
[Raw results](coverage_quadrature.txt)

| $s$ | Coverage | $s$ | Coverage |
|---:|---:|---:|---:|
| 0 | .9900532680 | 7 | .9554775490 |
| 2 | .9863518652 | 8 | .9676070696 |
| 4 | .9722733475 | 10 | .9858868597 |
| 5 | .9615764777 | 12 | .9830247363 |
| 6 | .9536426581 | 20 | .9668889691 |
| 6.3558444 | .9529047744 | 50 | .9533297940 |
| 6.5 | .9530324771 | 100 | .9509298460 |

**Proved here.** Write $D=(Y-X)/\sqrt2$, $m=s/\sqrt2$, and rotate the first axis along $b$. Then $v=D_1=m+Z$ with
$Z\sim N(0,1)$, and $U=\|D_\perp\|^2\sim\chi^2_{24}$ independently. The midpoint $M=(X+Y)/2-\theta\sim N(b/2,I/2)$ is
independent of $D$. The scaled centre error is $\sqrt2 M+\beta D$, with $\beta=-1/3$ on the small branch and
$\beta=a/T-1$ on the large one. Conditional coverage at squared radius $q$ is $F_{25,\lambda}(2q)$, with
$\lambda=(m+\beta v)^2+\beta^2 U$.

**Computed in floating point.** The first Gauss–Legendre integration splits at $v^2+U=39$ and uses rectangular cutoffs
$|Z|\le10,\ U\le140$. Their omitted probability is bounded by the sum of the two tail probabilities, evaluated as
$2.33\times10^{-18}$. The second integration instead uses $\|D\|$ and its axial direction cosine, splits the radial
integral at $\sqrt{39}$, and uses a different noncentral-CDF routine. Orders 48, 64 and 96 in both integrals put the
lowest coverage between 0.952904774440419 and 0.952904774440425, with locations differing by less than $3\times10^{-7}$.
The grid scan brackets the interior minimum before the local optimizations. The separate tail proof identifies the full
half-line's infimum. [Quadrature source](coverage_quadrature.py)

**Not established.** The quadrature comparisons give empirical accuracy. Neither a certified minimizer on the compact
interval nor a rigorous error bar on its optimized value is claimed.

**Proved here.** The two reported crossings are unique. The gate probability decreases by noncentral chi-square
ordering. For the joint event, condition on all perpendicular coordinates after rotation. Up to scaling, the two
remaining axial variables are $Y_1-X_1$ and $2X_1+Y_1-3\theta_1$. Their means are both $s$, their covariance is $-1$,
and the two constraints are centred intervals or the empty set. In a bivariate normal with negative correlation and
nonnegative means, increasing either mean decreases the mass of a centred rectangle. Indeed its derivative in that mean
equals the marginal density times the other interval's conditional probability at the left edge, minus the analogous
product at the right edge. The left density is smaller or equal. The other coordinate's conditional mean at the left
edge has larger or equal absolute value, since the conditional means at the two edges are symmetric about a nonnegative
value and the regression slope is negative. The inequality is strict for positive means and positive finite widths.
Such perpendicular sections have positive probability. Integration establishes strict decrease for $s>0$.

## Files and how to run

| File | Content |
|---|---|
| `CERTIFICATE.md`, `CERTIFICATE.tex`, `CERTIFICATE.pdf` | what the compact certificate proves and what it assumes (detailed; one page) |
| `TAIL.md` | tail proof for s ≥ 11.74, both exact quantiles |
| `tables.py` | outward-rounded tables (standard library only); interval tests of quantiles, root and gate; writes `tables.log` and the binary tables `z.bin`, `r.bin`, `small.bin`, `large.bin` |
| `cells.cpp` | integer-only cell sums over the binary tables; prints `anchors.csv` (189 anchors, lower bounds scaled by 2³²) |
| `grid.py` | interpolation to the 3,007-point fine grid and the continuum bound; writes `grid.csv`, prints `certificate.log` |
| `capped.py` | reference-sphere lower bound at 44/√2 and the tail coefficient K; prints `capped.log` |
| `run.sh` | runs the four steps above in order |
| `coverage_quadrature.py`, `coverage_quadrature.txt` | the floating-point computation of the coverage (NumPy, SciPy) and its output |

The certificate needs Python 3 (standard library only) and a C++17 compiler (`g++`):

    ./run.sh                       # or: PYTHON=/path/to/python3 ./run.sh

It takes about ten seconds on one core and regenerates the binary tables (not stored in the repository), the compiled
`cells`, `anchors.csv`, `grid.csv` and the three logs; the output is deterministic, and a rerun reproduces the stored
`anchors.csv`, `grid.csv`, `tables.log`, `certificate.log` and `capped.log` byte for byte. The floating-point
computation needs NumPy and SciPy:

    python coverage_quadrature.py > coverage_quadrature.txt

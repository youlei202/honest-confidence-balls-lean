# Lower bound on the zero-bias radius, and related zero-bias facts

This file gives the lower end of the bracket $23.427<nR(0)^2\le24.5$ at $d=25$, $\delta=.05$ (the upper end is the
rule of result 1; see [README](README.md)). It contains a lower bound valid for every $(d,\delta)$ (section 2), its
instance at $d=25$ (section 3), the fixed-$\delta$ second-order expansion at zero bias (section 4), bounds at other bias
lengths (section 5), and an earlier gated rule with a larger fallback (section 6). Section 7 states how far each item has
been checked. The numbers are recomputed by [`check_bracket.py`](check_bracket.py) (output
[`check_bracket.log`](check_bracket.log)); the grid of [`calibrate_grid.py`](calibrate_grid.py) evaluates inequality (3)
and the second-order formula (6) for every $(d,\delta)$ of the grid.

## 1. Setting

Observe independent Gaussian vectors, a trusted $X\sim N_d(\theta,I_d/n)$ and an auxiliary $Y\sim N_d(\theta+b,I_d/n)$.
Both $\theta\in\mathbb R^d$ and $b\in\mathbb R^d$ are unknown and unrestricted. A procedure, possibly randomized, reports
a Euclidean ball $C(X,Y)$.

- Honesty: $P_{\theta,b}(\theta\in C)\ge1-\delta$ for every $\theta$ and every $b$.
- Joint width at bias length $r$: $R(r)$ is the infimum, over honest procedures (the procedure may be designed for this
  $r$), of the numbers $\rho$ with $\inf_{\theta,\|b\|=r}P_{\theta,b}(\theta\in C\text{ and }\mathrm{rad}(C)\le\rho)\ge1-\delta$.

Scale observations and parameters by $\sqrt n$ and write $n=1$, $s=\|b\|$, and $q$ for a squared cap; in original units
$s=\sqrt n\,r$ and $q=n\rho^2$. Put $M=(X+Y)/2$, $D=Y-X$, $T=\|D\|^2/2$. Then

$$M\sim N_d(\theta+b/2,I_d/2),\qquad D\sim N_d(b,2I_d),\qquad M\perp D.$$

Write $F_{d,\ell}$ for the noncentral chi-square CDF with noncentrality $\ell$, and $F_d=F_{d,0}$.

## 2. A Gaussian-prior lower bound for every $d$ and $\delta$

**Theorem 1.** Fix $d\ge1$, $0<\delta<1/2$ and $q\ge0$. If, for some $k>0$ and $c\ge0$,

$$F_d(c)\,F_d(2q)<1-\delta \tag{1}$$

and

$$F_d\!\left(\frac{c}{1+k/2}\right)\left[1-F_d\!\left(q\,\frac{2+k}{1+k}\right)\right]>\delta, \tag{2}$$

then no honest procedure achieves the joint cap $q$ at zero bias, that is $nR(0)^2>q$. This includes randomized and
non-invariant procedures. An equivalent necessary condition for a feasible cap $q$, whenever $F_d(2q)>1-\delta$, is
that for every $k>0$

$$\left[1-F_d\!\left(q\,\frac{2+k}{1+k}\right)\right]F_d\!\left(\frac{F_d^{-1}\big((1-\delta)/F_d(2q)\big)}{1+k/2}\right)\le\delta. \tag{3}$$

**Proof.** First use a proper diffuse prior $\theta\sim N_d(0,a^2I)$. Compare zero bias with the independent prior
$b\sim N_d(0,kI)$. Let $A=\{\mathrm{rad}(C)^2\le q\}$. The two posterior variances of $\theta$ are

$$v_{0,a}=(a^{-2}+2)^{-1},\qquad v_{k,a}=\big(a^{-2}+1+(1+k)^{-1}\big)^{-1}.$$

A ball of radius $\sqrt q$ captures at most $F_d(q/v)$ from an isotropic normal posterior of variance $v$, regardless of
its centre. Thus

$$P_{0,a}(A)\ge\frac{1-\delta}{F_d(q/v_{0,a})},\qquad \delta\ge\big[1-F_d(q/v_{k,a})\big]\,P_{k,a}(A). \tag{4}$$

Under the two marginal observation experiments, $(M/a,D)$ converges in total variation to a common independent
$N_d(0,I)$ factor and, respectively, $D\sim N_d(0,2I)$ or $D\sim N_d(0,(2+k)I)$. Gaussian covariance convergence proves
this directly. Total variation convergence transfers the testing ROC, uniformly over all tests, including the
data-dependent event $A$.

The likelihood ratio of the second diagnostic law to the first increases with $T$. Neyman–Pearson therefore says that an
event of given zero-bias probability has smallest prior probability when it is a lower threshold in $T$. In the limit
$a\to\infty$, the posterior variances become $1/2$ and $(1+k)/(2+k)$. Combining this ROC with (4) proves (3). The
explicit strict-threshold version (1)–(2) follows immediately. Because the inequalities are strict, they hold for all
sufficiently diffuse proper priors; no improper-prior or translation-averaging gap is present. $\square$

## 3. The instance at $d=25$, $\delta=.05$

Take the rational inputs $q=23.427$, $k=1.23$, $c=38.11$. Then

$$F_{25}(38.11)\,F_{25}(46.854)\in[.949998721691293926318360301076,\ .949998721691293926318360301077],$$

$$F_{25}(38.11/1.615)\,\big[1-F_{25}(23.427\cdot3.23/2.23)\big]\in[.0500092238230686377899935059502,\ .0500092238230686377899935059503].$$

These enclosures are as stated by a program in exact rational arithmetic (the positive series
$P(a,z)=\frac{e^{-z}z^a}{\Gamma(a+1)}\sum_{j\ge0}\frac{z^j}{(a+1)_j}$, $a=25/2$, a geometric bound on the omitted terms,
and rational bounds for $e^{-z}$, square roots and $\pi$). That program is **not included here and has not been run or
checked**. What is included is a double-precision recomputation ([`check_bracket.log`](check_bracket.log), lines V1):
.9499987216912942 and .0500092238230687, which agree with the enclosures to 15 decimal places (differences below
$10^{-15}$). The margins to the thresholds .95 and .05 are $1.3\cdot10^{-6}$ and $9.2\cdot10^{-6}$, far larger than
these differences. Both strict tests (1)–(2) pass, and continuity gives an open neighbourhood
of infeasibility, so

$$nR(0)^2>23.427\qquad(d=25,\ \delta=.05).$$

With the upper bound 24.5 of result 1, the radius endpoints differ by the factor $\sqrt{24.5/23.427}=1.0226$, a gap of
2.26% in radius. Relative to the trusted radius $\sqrt{\chi^2_{25,.95}}$ the bracket is $(.7888,\ .8067]$.

## 4. Fixed $\delta$, $d\to\infty$: the zero-bias second-order term

**Theorem 2.** Fix $0<\delta<1/2$. Let $z_a=\Phi^{-1}(a)$, and let $y_\delta$ be the unique solution of

$$\Phi(y_\delta+2z_{\sqrt\delta})\,\Phi(y_\delta)=1-\delta. \tag{5}$$

Put $x_\delta=y_\delta+2z_{\sqrt\delta}$. Then

$$nR(0)^2=\frac d2+\sqrt{\frac d2}\,y_\delta+o(\sqrt d). \tag{6}$$

At $\delta=.05$: $x_\delta=1.6518716401$, $y_\delta=3.1720087904$, and the coefficient of $\sqrt d$ is
$y_\delta/\sqrt2=2.2429489257$. At $d=25$ the two leading terms give 23.715, inside the bracket of section 3.

**Lower proof.** Write a proposed cap as $q_d=d/2+\sqrt{d/2}\,y+o(\sqrt d)$. In (3), take $k=\sqrt8\,t/\sqrt d$,
$t\ge0$. The chi-square CLT gives $F_d(2q_d)\to\Phi(y)$. If $x=\Phi^{-1}\big((1-\delta)/\Phi(y)\big)$, the necessary
inequality becomes

$$\Phi(x-t)\,\Phi(t-y)\le\delta\quad\text{for every }t\ge0. \tag{7}$$

For a feasible coefficient, $x,y>0$. Log-concavity of $\Phi$ shows
$\sup_{t\ge0}\Phi(x-t)\Phi(t-y)=\Phi((x-y)/2)^2$, attained at $t=(x+y)/2$. Therefore $x-y\le2z_{\sqrt\delta}$, and the
least possible $y$ is (5). The finite prior proof of Theorem 1 makes this a bound on all procedures. If a
normalized-cap subsequence diverges to $-\infty$, the oracle central chi-square bound already rules it out. Boundary
cases $\Phi(y)=1-\delta$ follow by a limit, and cannot attain equality in (7).

**Upper proof.** For any fixed $\varepsilon>0$, pool at $M$ when $T\le A_d=d+\sqrt{2d}\,x_\delta$, using squared radius
$q_d=d/2+\sqrt{d/2}(y_\delta+\varepsilon)$, and report the whole space otherwise. Zero-bias joint success is exactly

$$F_d(A_d)\,F_d(2q_d)\longrightarrow\Phi(x_\delta)\,\Phi(y_\delta+\varepsilon)>1-\delta.$$

At bias noncentrality $\ell=\|b\|^2/2$, independence of $M$ and $D$ makes the miss exactly

$$F_{d,\ell}(A_d)\,\big[1-F_{d,\ell}(2q_d)\big]. \tag{8}$$

A noncentral chi-square CLT is uniform when $\ell/\sqrt{2d}$ remains bounded. Outside a large bounded interval of this
normalized noncentrality, the acceptance probability alone bounds (8); Chebyshev gives a uniform bound tending to zero
as that interval grows. Hence the supremum in (8) converges to $\Phi((x_\delta-y_\delta-\varepsilon)/2)^2<\delta$. Thus
the finite rule is exactly honest, with strict target success, for all sufficiently large $d$. A trusted fallback with
unconditional error below the strict honesty margin makes it finite. Send $\varepsilon\downarrow0$ to prove (6).
$\square$

**Error allocation.** At the target, the limiting diagnostic failure and conditional pooled non-coverage are
$\alpha=1-\Phi(x_\delta)$ and $\beta=1-\Phi(y_\delta)$, with $(1-\alpha)(1-\beta)=1-\delta$. At $\delta=.05$,
$\alpha=.04928036026$ and $\beta=.000756942123$. The honesty constraint is the worst-alternative condition
$\Phi((x_\delta-y_\delta)/2)^2=\delta$. Almost all failure of the target joint event is allocated to diagnostic
rejection; an equal split of $\delta$ gives a different optimisation.

**Consistency with the large-deviation regime.** As $\delta\downarrow0$, $y_\delta/\sqrt2\sim(1+\sqrt2)\sqrt{\log(1/\delta)}$.
This agrees with the zero-bias ($p=0$) coefficient of the expansion for $L=\log(1/\delta)\to\infty$ with $d/L\to\infty$
(taken as given here),
$nR(r)^2=d\,\frac{1+p}{2+p}+\sqrt{dL}\Big\{\frac{4\sqrt{1+p}}{(2+p)^2}+\frac{2\sqrt{p^2+2p+2}}{2+p}+o(1)\Big\}$ with
$p=nr^2/d$, which at $p=0$ gives $4/4+2\sqrt2/2=1+\sqrt2$.

## 5. Other bias lengths

**Corollary 3.** For every $d$, $0<\delta<1/2$ and every bias length $r$,

$$nR(r)^2\ge\max\Big\{\tfrac12\chi^2_{d,1-\delta},\ z_{1-\delta}^2,\ nR(0)^2\Big\},$$

and any lower bound from Theorem 1 can replace $nR(0)^2$.

**Proof.** The first bound follows by revealing a fixed bias vector and using a diffuse prior on $\theta$: the
posterior variance of $\theta$ tends to $1/2$, so even the optimal small ball captures at most $F_d(2q)$. For the second,
compare $(\theta,b)=(0,b_0)$ and $(he,b_0-he)$ with $\|b_0\|=r$; their auxiliary distributions coincide. If $h>2\rho$,
the event that a ball of radius at most $\rho$ covers 0 implies that it misses $he$. The two testing errors are at most
$\delta$, and the minimum sum of errors for trusted normals separated by $h$ is $2\Phi(-h/2)$, forcing
$\rho\ge z_{1-\delta}$. Finally, from a procedure attaining a cap on shell $r$, fix $b_0$ on that shell and define
$C'(X,Y)=C(X,Y+b_0)$. It remains honest over every bias and attains the same cap at zero bias. Hence $R(r)\ge R(0)$.
$\square$

This does not prove that $R(r)$ is monotone in $r$.

## 6. An earlier gated rule with a larger fallback

Let $Q_{25,.999}$ be the exact .999 quantile of $\chi^2_{25}$ and report

$$C(X,Y)=\begin{cases}B\big((2X+Y)/3,\ \sqrt{24.5/n}\big), & T=n\|Y-X\|^2/2\le39,\\ B\big(X,\ \sqrt{Q_{25,.999}/n}\big), & T>39.\end{cases} \tag{9}$$

The small branch is the same as in result 1; the fallback is the 99.9% trusted ball, larger than the trusted 95% ball.
Result 1 replaces it by the ball of the exact trusted radius about a positive-part Stein point, so that the report is
never larger than the trusted ball.

**Exact integral.** Let $U$ be the first coordinate of a uniform direction on $S^{24}$. Under zero bias,
$T\sim\chi^2_{25}$, $(U+1)/2\sim\mathrm{Beta}(12,12)$ and $T\perp U$. For bias length $s$ the likelihood multiplier
for $D$ is $\exp\{s\sqrt{T/2}\,U-s^2/4\}$. The small-ball centre is $M-D/6$; conditional on $D$, the noncentrality of
twice its squared error is $\ell(s,T,U)=s^2/2+T/9-(2/3)s\sqrt{T/2}\,U$. So the joint probability of accepting and
missing is

$$m(s)=\int_0^{39}\!\!\int_{-1}^{1}e^{s\sqrt{t/2}\,u-s^2/4}\big[1-F_{25,\ell(s,t,u)}(49)\big]\,dH(u)\,dF_{25}(t),$$

with $H$ the law of $U$, and the zero-bias joint success is $j(0)=\int_0^{39}F_{25,t/9}(49)\,dF_{25}(t)$. The total miss
is at most $\sup_s m(s)+.001$. For $s\ge12$, $T\le39$ implies $D_1\le\sqrt{78}$ with $D_1\sim N(s,2)$, so
$m(s)\le\Phi((\sqrt{78}-12)/\sqrt2)<.012536266$. Between grid points of bias length, for any event function
$0\le g\le1$ of the observations, $\big|\frac{d^2}{ds^2}E_sg\big|\le\int_{z^2>1}(z^2-1)\phi(z)\,dz=2\phi(1)$.

**Stated outward bounds (not checked here).** An interval-arithmetic certificate for (9), which is **not included
here and has not been run or audited**, states $\max_{s\in\{0,.1,\dots,12\}}m(s)\le.047758699257804$,
$\sup_{0\le s\le12}m(s)\le.048363626069102$, $\sup_{s\ge12}m(s)\le.012536265899818$, $j(0)\ge.953339820525970$, and
a uniform miss bound below .0493636261.

**Double-precision check** ([`check_bracket.log`](check_bracket.log), lines V2). Quadrature over $s\in[0,14]$ in steps
of .05: the largest pooled-branch miss is .044847, at $s=6.25$ (Monte Carlo with $10^6$ draws: .04508); at $s=12$ it is
$4.8\cdot10^{-5}$; with the .001 fallback the total miss is at most about .0458. Zero-bias joint success .9533611
(Monte Carlo .95315). The stated outward bounds are larger than these values, as they should be.

**Comparison with the midpoint.** Pooling at the midpoint $M$ with a whole-space fallback needs a squared cap of about
27.70 at $d=25$ (V3, last line of the log, numerical search). The gain to 24.5 comes from the centre weight 1/3.

## 7. How far each item has been checked

| Item | Check | Status |
|---|---|---|
| Theorem 1 (proof) | re-derived by hand by an independent reader | holds |
| Section 3, the two strict inequalities | double-precision recomputation (V1); the exact-rational program is not included and has not been run or checked | agree with the stated enclosures to 15 decimal places; margins $1.3\cdot10^{-6}$ and $9.2\cdot10^{-6}$ |
| Theorem 2, constants $x_\delta$, $y_\delta$, $\alpha$, $\beta$ at $\delta=.05$ | recomputed (V3) | reproduced to all printed digits |
| Theorem 2, proof | the lower-bound derivation (choice of $k$, normal limits, the supremum $\Phi((x-y)/2)^2$) and the outline of the upper proof re-derived by hand by one independent reader; the two limit steps (uniform CLT and tails) checked once by hand by a second reader, whose written record is not included here | outline holds; the limit steps were found correct in that single check and have not been independently re-derived |
| Small-$\delta$ limit $1+\sqrt2$ | analytic ($z_{\sqrt\delta}\approx-\sqrt L$, $x\approx\sqrt{2L}$); numerically 1.95, 2.15, 2.26 times $\sqrt L$ at $\delta=10^{-4},10^{-8},10^{-16}$ (V3) | holds analytically; slow numerical approach. The log line at $\delta=10^{-40}$ (4.42) is meaningless: $1-\delta$ rounds to 1 in double precision |
| Corollary 3 | checked by hand | holds (elementary) |
| Rule (9): honesty and zero-bias joint success | double-precision quadrature and Monte Carlo (V2) | confirmed numerically; its outward certificate is not included and was not checked |
| Midpoint comparison 27.70 | numerical search (V3) | consistent: the gain comes from the centre weight 1/3 |

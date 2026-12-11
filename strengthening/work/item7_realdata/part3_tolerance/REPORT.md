# Bias tolerance and the 95% joint radius

This is a **finite-sample illustration of a tolerance trade-off for one auxiliary**. It is not a consequence of the asymptotic statements A1–A4. I calibrated a randomized version of the item-1 gated rule at $n=1$. The results concern a Gaussian model with the survey standard errors held fixed. One realization of the vaccine surveys cannot establish coverage.

## Main result

The zero-tolerance rule loses its small-radius guarantee at a bias length of about **0.265** in both surveys. Recalibration retains most of the gain at small tolerances. By $\varepsilon=10$ the radius reduction is down to **1.63% for B** and **3.02% for A**. The final gains near the crossings are only a few parts per million.

| Quantity | B, 8 coordinates | A, 11 coordinates |
|---|---:|---:|
| Trusted radius | 3.937933 | 4.435667 |
| Radius ratio at zero for both curves | **0.771474** | **0.718365** |
| Last tolerance with the fixed rule's small radius | 0.265076 | 0.265703 |
| Fixed ratio above that point | 1.005140 | 1.004506 |
| Recalibrated ratio at 3 | 0.889074 | 0.837473 |
| Recalibrated ratio at 10 | 0.983738 | 0.969841 |
| Recalibrated ratio at 20 | 0.998952 | 0.994644 |
| Numerical crossing of 1 | 22.157832 | 30.470655 |
| Last hundredth strictly below 1 | **22.15** | **30.47** |
| Ratio there | 0.999996713 | 0.999999821 |
| Ratio one hundredth later | 1.000000909 | 1.000002557 |

The strict inequality matters. B's equality point rounds to 22.16, where the ratio already exceeds 1. I report the last hundredth on the improving side. The crossings depend on the imposed slack, the choice of outer sphere, the weight search and the noise equalization. They do not locate a limit on all honest procedures. The ordinary trusted ball remains available at ratio 1. The figure keeps the gated curves uncapped.

**Weight sensitivity.** I let the inner pooling weight vary continuously in the main search. At the last improving hundredth the weights are 0.006482 for B and 0.006092 for A. Restricting the search to item 1's original 17 weights (0.20 through 0.50 in steps of 0.02, plus 1/3), with the same slack and outer rule, gives zero ratios **0.771720 and 0.718451** and last improving hundredths **5.02 and 6.93**, respectively. The restricted ratios at the next hundredth are 1.000354 and 1.000454. Thus the long tail of very small improvements relies on allowing very low weights.

[Figure as PDF](semi-synthetic_tolerance.pdf) · [Figure as PNG](semi-synthetic_tolerance.png) · [B curve](curve_B.csv) · [A curve](curve_A.csv)

![Tolerance curves and semi-synthetic benchmark positions](semi-synthetic_tolerance.png)

## Semi-synthetic placement using each benchmark as truth

For each retained date $i$ I used the supplied alignment, subtracted the scenario benchmark at the trusted date and divided by the trusted standard error. The marker is the Euclidean norm of these coordinates. All five scenarios use the same supplied alignment. The early markers use only the retained coordinates through 8 March 2021. Placing them on the full-dimensional horizontal axis is equivalent to padding the omitted coordinates with zeros for display. This does not estimate the omitted biases or recalibrate a 4- or 7-dimensional rule.

**Semi-synthetic bias lengths in trusted standard-error units**

| Benchmark scenario | B, all 8 | B, early 4 | A, all 11 | A, early 7 |
|---|---:|---:|---:|---:|
| −10% | 19.947 | 6.644 | 29.632 | 15.783 |
| −5% | 16.736 | 5.407 | 26.167 | 14.069 |
| 0% | **13.553** | **4.179** | **22.707** | **12.357** |
| +5% | 10.426 | 2.971 | 19.253 | 10.647 |
| +10% | 7.423 | 1.822 | 15.810 | 8.942 |

Every point estimate is past the fixed rule's jump. At the baseline full-length markers, evaluating the recalibrated curves gives ratios **0.992639 for B** and **0.996720 for A**. Those are readings of hypothetical, prespecified tolerances. Choosing a tolerance from the same data would require another analysis. No observed confidence ball was constructed, and there is no benchmark inclusion or real-data coverage claim.

The scenario span measures sensitivity to the assumed benchmark. It has no assigned probability. Conditional on each benchmark being exact, on the date adjustment and reported errors being fixed, and on independent Gaussian auxiliary sampling, a conservative pointwise 95% interval for the true bias length is the observed norm plus or minus $q_{\max}\sqrt{\chi^2_{k,.95}}$, truncated below at zero. Here $k$ is the number of included coordinates and $q_{\max}$ is their largest original SE ratio. This follows from the reverse triangle inequality and $\|\operatorname{diag}(q_i)Z\|\le q_{\max}\|Z\|$. The half-widths are **0.831, 0.650, 0.457, 0.386** in table-column order. They exclude benchmark, alignment, dependence and SE estimation error. The observed norm can be upward biased. The trusted point estimates are rounded to whole percentages (up to 0.005 in proportions), but they do not enter these lengths. Their rounding can affect the observed direction used in simulation.

[All semi-synthetic positions, conditional intervals and curve readings](semi-synthetic_positions.csv) · [Semi-synthetic coordinates](semi-synthetic_coordinates.csv)

## Data, model and rule

I verified SHA-256 `432cdeefa85bf145e0452e72f286c19c9c9f07b641de2b64646352d9098761d6` before reading [the prepared input](../prepared/vaccine_waves.csv). I read [the preparation script](../prepare_vaccine.py) and used the supplied columns without rebuilding them. A uses all 11 trusted dates. For B I retained the least absolute date gap within each auxiliary date, breaking ties toward the earlier trusted date. The retained 2021 dates are Jan 11, Feb 1 and 22, Mar 1 and 22, Apr 5 and 19, and May 10. The Jan 18 B wave was equally far from Jan 11 and 25. The last retained early B date is Mar 1. [Wave choices, ratios and added noise](wave_configuration.csv) record the reduction.

The target is true uptake at the trusted end dates, in units of each trusted SE. I assume independent waves within each study, independent studies, unbiased trusted observations, additive auxiliary bias, known positive standard errors and a Gaussian model on the unrestricted real scale. These assumptions were not verified. Write
$$
X\sim N(\theta,I_d),\qquad Y\sim N(\theta+b,\operatorname{diag}(q_i^2)),\qquad
q_i=\mathrm{SE}_{\mathrm{aux},i}/\mathrm{SE}_{\mathrm{trusted},i}.
$$
For each survey separately, put $q=\max_i q_i$. Add independent $N(0,q^2-q_i^2)$ noise to each auxiliary coordinate to obtain $Y'$. This preserves the mean and makes the covariance $q^2 I$. Probabilities average over the added noise. The original ratios span 0.145876–0.211110 for B and 0.057388–0.102978 for A. Equalization gives up precision. Neither the marker calculation nor the lower bounds require it.

Write $D=Y'-X$, $L=\sqrt{1+q^2}$, $T=\|D\|^2/L^2$, and $R_T=\sqrt{\chi^2_{d,.95}}$. The reported ball has center $X+\omega D$ and radius $R$.

| Branch | Weight $\omega$ | Radius $R$ |
|---|---|---|
| $\|D\|\le G$ | $w$ | $r$ |
| $\|D\|>G$ | $\min(1,a/\|D\|^2)$ | $c$ |

I chose 0.9525 as the numerical target for **both** total coverage $H(s)$ and joint small-and-covered probability $J(\varepsilon)$, where $s=\|b\|$. This adds 0.0025 to the requested level. The item-1 outer reference at 0.9501 would converge to less than that target at large bias. I therefore used $c^2=\chi^2_{d,.9526}$, retaining the 0.0001 reference cushion above the calibration target. As in [item 1](../../item1_rule/calibrate_grid.py), $a$ is $0.9995a_0$ rounded down to three decimals, with $(d-3)\operatorname{asinh}(c/\sqrt{a_0})=c\sqrt{a_0}$.

| Survey | $c$ | $a_0$ | $a$ | $w$ at zero | $G$ at zero | $r$ at zero |
|---|---:|---:|---:|---:|---:|---:|
| B | 3.958173 | 3.538936 | 3.537 | 0.272708 | 4.082785 | 3.038013 |
| A | 4.455654 | 5.975280 | 5.972 | 0.315563 | 4.484260 | 3.186429 |

For a fixed rule, $R_C(\varepsilon)$ is the smallest radius threshold for which coverage **and** reported radius at most the threshold have joint probability at least 0.95 for every $s\le\varepsilon$. The small-branch success event is the intersection of two inverse images of balls under linear maps of $(X-\theta,Y'-\theta)$. This set is convex and centrally symmetric. Its Gaussian measure under a shift along a line is even and log-concave by Gaussian log-concavity under marginalization, hence nonincreasing with nonnegative shift. Rotation invariance makes the direction immaterial. Thus $J(\varepsilon)$ is the worst inner joint probability over the entire tolerance ball. Since $r<c$, an honest rule has $R_C=r$ if $J(\varepsilon)\ge.95$ and $R_C=c$ otherwise. Solving $J=.95$ for the fixed zero-calibration gives the two jumps. Recalibrating targets $J=.9525$ each time.

## Quadrature and numerical checks of uniform coverage

Rotate $b$ to $se_1$. The difference has axial coordinate $s+Lz$ and perpendicular length $Lu$, with independent $z\sim N(0,1)$ and $u\sim\chi_{d-1}$. Conditional on $D$, the center error has mean $m=L^{-2}b+(\omega-L^{-2})D$ and covariance $\sigma^2 I$, where $\sigma=q/L$. Integrate the conditional noncentral chi-square probability $F_{d,\|m\|^2/\sigma^2}(R^2/\sigma^2)$ against the two densities. The inside integral is $J$, and their sum is $H$.

- `quadrature.cpp` and `model.py` split the integrals at the gate, use Gauss–Legendre panels on $|z|\le8$, $0\le u\le11$, and interpolate tabulated conditional CDF values. Omitted probability is below $10^{-14}$ by the two marginal tails. The main search uses orders 10 and 12, then 14 and 16 for the axial and perpendicular coordinates. The final check uses 18 and 20 with a finer table. The maximum anchor change between the last two orders was $1.74\times10^{-9}$.
- `optimize_rules.py` and `calibrate.py` minimize $r$ numerically over $G$ and the pooling weight. They follow solutions with both constraints binding, zero derivative in $s$ at the coverage minimum, and tangency of the two constraints in $(\log w,G)$. They check the minimum by a grid and local refinement. A constrained search with successively added bias lengths provides alternate starts. Two displaced starts at 13 tolerances per survey returned ratios within $9\times10^{-11}$ of the main search. This is the best solution found, without a global optimality certificate. The outer parameters are fixed.
- The main grid uses steps 0.10 from 0 to 2, 0.25 to 8, and 0.50 to 34. Additional solves bracket the fixed jump and check hundredths near each equality root. The B and A tables have 109 and 108 distinct tolerances. The restricted-weight comparison uses half units through its crossing and the two neighboring hundredths. Each `curve_*.csv` gives the actual gate length, threshold in $T$, squared inner radius, fitted weight, probabilities and ratios. `crossing_*.csv` and `item1_weights*.csv` retain the root and grid comparisons.
- `verify.py` independently reverses the order of integration, using $u=(G/L)\sin t$ where the gate intersects the axial slice, 24-point panel rules and direct SciPy noncentral CDF values. Across the 247 selected calibrations including the weight-grid comparison, its maximum discrepancy at the joint endpoint or fitted coverage minimum was below $1.2\times10^{-11}$. The minimum refined coverage was 0.9524999994 and the smallest rechecked endpoint joint probability was 0.95249999996. These are floating-point results.

**Extending the check past a finite grid.** On $[0,\varepsilon]$, $H(s)\ge J(\varepsilon)$. From $\varepsilon$ to $S=G+3.85L$ I used anchor spacing at most $0.40q$ and included the fitted minimum. For failure probability $p=1-H$ between anchors $s_0,s_1$ at distance $h$, Hölder's inequality applied to the shifted density of $Y'$ gives
$$
p((1-t)s_0+ts_1)
\le p(s_0)^{1-t}p(s_1)^t\exp\{t(1-t)h^2/(2q^2)\}
\le \max(p(s_0),p(s_1))\exp\{h^2/(8q^2)\}.
$$
The factor follows by completing the square in the two densities. This yields a minimum interpolated coverage bound of **0.95154066** from 32,965 numerical anchors.

For $s\ge S$, condition on $Y'$ and apply Hwang and Casella's positive-part sphere result to $X-Y'$ with the outer center used everywhere. The reference coverage is at least 0.9526. See [the local manuscript, Theorem 3.1, p. 15](../../item1_rule/sources/hwang_casella_cornell_manuscript.pdf) and [the item-1 audit](../../item1_rule/independent_check.md). Changing the center and radius inside the gate costs at most $P_s(T\le G^2/L^2)$, a decreasing noncentral chi-square CDF with noncentrality $s^2/L^2$. Subtracting its value at $S$ gave a worst tail bound of **0.95255932**. The interpolation and tail arguments are analytic. Their numerical inputs were not enclosed with outward rounding, so the uniform check is numerical evidence, not a machine-certified proof. See `anchors_*.csv`, `verification_*.csv` and `multistart_*.csv`.

## Simulation at the actual ratios

`simulate.py` draws $X$ and the raw auxiliary errors at their original wave-specific scales, then adds independent equalizing noise. I set $\theta=0$ by translation invariance. The three unit directions are the first coordinate, the equal-coordinate vector and the observed aligned auxiliary minus trusted estimate divided by each trusted SE and normalized. The observed direction uses the printed data without treating a benchmark as true.

Every cell has **1,000,000 Gaussian draws**. For each survey the four main tolerances are 0, 3, 10 and the last improving hundredth. The bias grid has spacing 0.5 from 0 through 12 and 2 from 14 through 40, augmented by the tolerance, fitted trough, its neighbors at ±0.25 and selected comparison lengths. Independent PCG64 streams use `SeedSequence([202612102375, d, k])` for direction indices 0, 1, 2 in the order given. Common random numbers across rules and lengths reduce noise in comparisons. `mc.cpp` uses squared norms and projections. Its counts are checked against vector calculations on the first 64 draws of each stream.

**Cell minima and pointwise one-sided 95% Clopper–Pearson lower limits**. $H$ ranges over every simulated bias and direction. $J$ ranges over the simulated lengths within the row's tolerance.

| Auxiliary | ε | Min H | H lower | Min J | J lower |
|---|---:|---:|---:|---:|---:|
| B | 0 | .952507 | .952156 | .952421 | .952069 |
| B | 3 | .952257 | .951905 | .952344 | .951992 |
| B | 10 | .952453 | .952101 | .952472 | .952121 |
| B | 22.15 | .952468 | .952117 | .952445 | .952093 |
| A | 0 | .952082 | .951729 | .952106 | .951753 |
| A | 3 | **.951975** | **.951622** | .952271 | .951919 |
| A | 10 | .952233 | .951881 | .952215 | .951863 |
| A | 30.47 | .952262 | .951910 | .952226 | .951874 |

The smallest main $H$ occurred at $s=6.203236$ in B's observed direction and at $s=6.119196$ in A's equal-coordinate direction. Lower endpoints of central two-sided 95% intervals there were 0.951837 and 0.951554. At $s=0.5$ the fixed zero rules' observed small-and-covered frequencies across both surveys ranged from 0.943197 to 0.944091, consistent with the sharp jump. Total coverage still passed.

I also simulated the restricted-weight rules at 0, 2, 4 and their respective last improving hundredths. Their smallest $H$ estimates and one-sided limits were 0.952278 (0.951926) for B and 0.952110 (0.951757) for A. Across both searches and both surveys, all 2,070 cells passed for $H$, and every in-tolerance cell passed for $J$. As a selection check, I used the 0.05/5,000 beta quantile for each lower limit, covering all 4,140 recorded $H,J$ probabilities by Bonferroni. The smallest simultaneous lower limit among required events was **0.951057**. These checks concern the simulated cells. The near-equality radius differences come from solving the quadrature equations, well below what simulation alone could resolve.

[Full B simulation](simulation_B.csv) · [Full A simulation](simulation_A.csv) · [B summary](simulation_summary_B.csv) · [A summary](simulation_summary_A.csv)

## Lower bounds over honest balls

The plotted bound applies to procedures satisfying the joint requirement uniformly in $\theta$ (in particular translation-equivariant procedures) and coverage uniformly in $\theta,b$. Work in the original unequal-variance experiment and restrict to **$b=-\theta$**. The auxiliary then has a fixed law and supplies only independent randomization. Write $F_d$ for the central chi-square CDF and $r$ for a candidate threshold. The following arguments give necessary conditions on $r$.

1. **Two points.** At $\theta=0$, the event of covering zero with radius at most $r$ has probability at least 0.95. At $\theta=t e_1$ with $t>2r$, the same event forces a miss, so has probability at most 0.05 by honesty. The optimal normal shift test gives minimum alternative probability $\Phi(\Phi^{-1}(.95)-t)$ among events with null mass at least 0.95. Taking $t\downarrow2r$ yields $r\ge\Phi^{-1}(.95)$ for every tolerance.
2. **Point prior versus a Gaussian prior.** Let $A=\{R\le r\}$. At zero, $P_0(A)\ge.95$. Under a $N(0,t^2 I)$ prior on $\theta$, $X\sim N(0,(1+t^2)I)$. Its likelihood ratio against the point prior increases with $\|X\|$, so $P_t(A)\ge m=F_d(R_T^2/(1+t^2))$. The posterior covariance is $vI$, $v=t^2/(1+t^2)$. A radius-$r$ ball has posterior mass at most $F_d(r^2/v)$, attained at the posterior mean. The integrated miss probability is therefore at least $m[1-F_d(r^2/v)]$ and at most 0.05. For any $m>.05$ this yields $r^2\ge v F_d^{-1}(1-.05/m)$. The numerical choices $t=1.316977$ for B and $1.221900$ for A give ratios **0.696068** and **0.676708** at zero. This and the two-point bound need joint success only at the origin.
3. **Uniform sphere.** Put $\theta$ uniformly on the sphere of radius $\varepsilon>0$. The posterior density on it is proportional to $\exp(X^\top\theta)$. If $r<\varepsilon$, a radius-$r$ ball cuts out at most an angular cap of half-angle $\arcsin(r/\varepsilon)$, by minimizing the cosine threshold over center lengths. Its posterior probability is largest when the cap is centered toward $X$, since the posterior superlevel sets are nested caps about that direction. Averaging this maximum gives the probability that $X$ lies within that angle of the true $\theta$. Rotate $\theta=\varepsilon e_1$. The statistic $(\varepsilon+Z_1)/\sqrt{\sum_{i>1}Z_i^2/(d-1)}$ has a noncentral $t$ distribution with $d-1$ degrees of freedom and noncentrality $\varepsilon$. The angle event requires it to exceed $\sqrt{d-1}\sqrt{\varepsilon^2/r^2-1}$. Thus for its 5th percentile $h$, $r\ge\varepsilon/\sqrt{1+\max(h,0)^2/(d-1)}$. If $h\le0$ no $r<\varepsilon$ works.
4. **Gaussian prior at positive tolerance.** Under the same normal prior as in step 2, the joint requirement implies integrated success at least $.95 F_d(\varepsilon^2/t^2)$ by counting only the prior mass in the tolerance ball. The posterior small-ball upper bound is $F_d(r^2/v)$. Hence $r^2\ge vF_d^{-1}(.95F_d(\varepsilon^2/t^2))$.

`bounds.py` takes the largest of these bounds, optimizing the two Gaussian scales separately by bounded scalar search. Any chosen positive scale gives a valid inequality. Quantiles and the curves in [B](lower_bound_B.csv) and [A](lower_bound_A.csv) are numerical evaluations. The lower bound does not establish that the gated rules are optimal.

## Failures, limits and reproduction

- The initial fixed-weight solver did not resolve 15 A trials with large weights. They are preserved in `pilot_unresolved_A.csv`. For any feasible inner solution the gate must contain the smallest gate of probability 0.9525 at $\varepsilon$. Even with $r=c$, the probability of missing **inside that mandatory gate** at a tested bias ranged from 0.070388 to 0.395075 for these trials. That already exceeds the allowed 0.0475. [The exclusion calculations](excluded_A.csv) resolve all 15. No selected calibration failed the simulation test.
- The study covers the specified 95% level. I did not test 99%, estimate dependence, validate the survey design or benchmark, propagate uncertainty in the SEs, prove a global optimum, certify quadrature with interval arithmetic, or simulate every tolerance on the plotted grid. The lower-bound argument and numerical evidence do not supply a finite-sample theorem from A1–A4.
- Run `nice -n 10 bash run.sh` in this directory. It compiles the two C++17 helpers locally, uses `python` at nice 10 with single-threaded numerical libraries, and runs at most two survey workers concurrently. `run.log` records versions and hashes. Each stage has its own log. `pilot_A.log` and `pilot_B.log` are preliminary continuation runs. The final CSVs and figure use the refined runs.
- `semi-synthetic_positions.py` computes and evaluates the scenario markers. `semi-synthetic_figure.py` renders one figure in both formats. `semi-synthetic_checks.py` regroups the source dates, recomputes the scenario lengths using the unaligned survey and own-date benchmark columns, checks the crossing and probability tables, inverts the binomial tail to check the lower limits, and verifies the figure files. All benchmark-as-truth outputs are labeled semi-synthetic. No network or external data were used.

- The first combined rerun stopped after calibration (launcher exit 143, cause undetermined). A fresh end-to-end run completed with exit 0. All 24 regenerated CSVs and both figure formats matched their earlier SHA-256 digests byte for byte. The retained pilot failure table also matched. See [run log](run.log), [file comparison](semi-synthetic_reproduction.log) and [final checks](semi-synthetic_checks.log). I inspected the full PNG and a rasterization of the PDF.

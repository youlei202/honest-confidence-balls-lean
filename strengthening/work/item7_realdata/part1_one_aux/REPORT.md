# One auxiliary survey and national vaccine uptake

**Result at 95%.** The gated rule chose the outer Stein branch in all four observed samples. Even the smallest discrepancy allowed by rounding exceeded its gate in each sample. There was **no observed reduction in radius**. The full-period gated centres moved by at most 0.206 percentage point for A and 0.322 for B. In the zero-bias Gaussian model the same rules can report radii of **0.7340** and **0.7917** times the usual trusted radius with joint small-ball and coverage probabilities of **0.96005** and **0.96426**.

**Only the gated rule and a buffered trusted rule passed the required simulation screen.** The usual trusted ball has exactly 95% Gaussian coverage by construction. Its smallest Monte Carlo lower limit fell below 95%, so I withheld it from the observed-data analysis along with all five borrowing comparators. I used a separately specified 95.5% Gaussian calibration for the eligible trusted comparison. Both the exact and buffered reference radii are available for the simulated size comparisons.

The base administrative benchmark is outside the two full-period gated balls and inside both early ones. Each of these four inclusions or exclusions can reverse under rounding. These observations describe one realization. They cannot establish coverage, identify true uptake, or show which survey is accurate.

## Observed protection at 95%

![Observed discrepancy and gate, with benchmark margins and rounding sensitivity](real_protection.png)

[Vector figure](real_protection.pdf) · [Decisions and radii](real_balls.csv) · [Every centre and percentage-point semiaxis](real_centres.csv) · [Scenario distances and rounding checks](real_scenarios.csv)

The table uses the printed trusted estimates. D is the observed Euclidean distance between standardized surveys. Gating uses D ≤ √G. Both displayed rules have radius c here. The gated weight is the fraction of the displacement from the trusted estimate toward the aligned auxiliary. Values in the last column span the coordinate semiaxes in percentage points (pp).

| Sample | d | D | √G | Gated weight | c in SE units | c / exact radius | Semiaxes in pp |
|---|---:|---:|---:|---:|---:|---:|---:|
| A all | 11 | 20.1802 | 4.5286 | 0.01463 | 4.4749 | 1.00885 | 2.628–7.588 |
| B all | 8 | 10.6755 | 4.1337 | 0.03094 | 3.9777 | 1.01010 | 2.336–6.745 |
| A early | 7 | 12.5476 | 3.9415 | 0.01735 | 3.7906 | 1.01066 | 2.226–5.391 |
| B early | 4 | 4.8975 | 3.5397 | 0.02060 | 3.1213 | 1.01333 | 1.833–4.196 |

Each entry below is a joint vector inclusion. A star means some admissible rounding errors reverse the result. The trusted comparison in this table uses the 95.5% calibration.

| Sample and rule | −10% | −5% | Base | +5% | +10% |
|---|---|---|---|---|---|
| A all, trusted | Out | Out | In* | In* | Out* |
| A all, gated | Out | Out | Out* | In | Out* |
| B all, trusted | Out | Out | Out* | In | Out* |
| B all, gated | Out | Out | Out* | In | In* |
| A early, trusted | Out* | In* | In* | In* | Out* |
| A early, gated | Out* | In* | In* | In* | Out* |
| B early, trusted | Out* | In* | In* | In* | Out* |
| B early, gated | Out | In* | In* | In* | In* |

For A all, the base margin (radius minus distance) changes from +0.05957 trusted SE units at the buffered trusted centre to −0.09485 at the gated centre. For B all the corresponding margins are −0.34824 and −0.53904. The +10% scenario for B all is just 0.00734 units inside the gated ball. Across 40 comparisons, 28 can flip, nine remain outside and three remain inside. All eight base comparisons can flip. The scenario columns vary the benchmark vector alone. The supplied alignment stays fixed.

### Data and units

I verified SHA-256 `432cdeefa85bf145e0452e72f286c19c9c9f07b641de2b64646352d9098761d6` before using [the prepared CSV](../prepared/vaccine_waves.csv). I read the [preparation script](../prepare_vaccine.py) and checked its alignment identity. I used the supplied rows unchanged, with no source rebuild. The trusted survey is the Ipsos/Axios probability panel. A is Facebook and B is Household Pulse. Each auxiliary estimate is shifted by subtracting the administrative change from trusted end date to auxiliary end date. This treats changes as fixed, with residual misalignment included in the unknown bias.

The target is true national uptake at each retained trusted end date. All waves run from January 11 to May 10, 2021. Early means through March 8 inclusive. Before splitting by period I kept the smallest absolute date gap per distinct auxiliary wave, breaking ties toward the earlier trusted date. B retains January 11, February 1 and 22, March 1 and 22, April 5 and 19, and May 10. The discarded January 25 wave tied January 11. February 8 and March 8 each lost to a same-date match. Early B thus ends March 1. A has 11 distinct matches. Absolute gaps are two days for A and zero or seven for B. [Wave selection and ratios](waves.csv) gives all dates, inputs and standardized differences.

Write σᵢ for trusted SE in proportion units. Divide each observation, target and benchmark by σᵢ. The model at n = 1 is independent X ∼ N(θ,I) and Y ∼ N(θ+b,diag(rᵢ²)), where rᵢ is auxiliary SE divided by σᵢ. Full-period ratios are 0.05739–0.10298 for A and 0.14588–0.21111 for B. I assume unbiased trusted sampling, Gaussian errors, known fixed SEs, independence across waves within each survey, and independence across surveys. None is verified for these panels. The calibrations use the actual vector r. All statements are per sample and per level, with overlapping samples across periods and sources.

For a centre C and radius R, test a benchmark vector u by comparing ‖u/σ − C‖ with R. In percentage points the set is an ellipsoid with centre coordinates 100σᵢCᵢ and semiaxes 100σᵢR. There is no common pp radius. The centre file gives both units, the coordinate shifts, and all semiaxes. A projection onto one coordinate is not a separate pointwise confidence interval calibrated at the joint level.

For rounding I allowed the full independent box of changes ±0.005/σᵢ in X, holding SEs, Y and scenarios fixed. Half-widths range from 0.295 to 0.851 SE over the full panel. I bounded D by its exact box extrema, allowed every possible branch and its weight range, and enclosed each coordinate of the resulting centres. The distance bounds use the nearest and farthest points of the enclosing box. An ambiguous enclosure was subdivided when the printed input and all corners supplied no reversal witness. In the scenario CSV, margin is radius minus distance, while the box and witness columns use distance minus radius. The rounding exercise is a sensitivity check. Sampling simulations use continuous Gaussian draws.

## Calibration and numerical evidence

Let q be the nominal chi-square quantile with d degrees of freedom and let p be the target coverage. The usual trusted radius is √q. I kept the [item-1 family](../../item1_rule/rule_family.py) and used raw squared distance D² for the gate. The equivalent threshold in the original D²/2 convention is G/2. No noise is added to either survey for the gated rule.

- If D² ≤ G, use centre X + w(Y − X) and squared radius k.
- Otherwise use centre X + min(1,a/D²)(Y − X) and squared radius c². Every G exceeds a.
- The buffered trusted rule always uses X and c². The outer radius exceeds √q slightly. This rule has no exact cap at the usual trusted radius.

The table gives the 95% parameters and the zero-bias radius ratio √(k/q). The bound column is a two-prior lower bound on the attainable ratio for the same unequal-variance experiment. The joint column is quadrature for the probability of both reporting the inner ball and covering θ at b = 0. The union column is a separate lower estimate from marginal probabilities.

| Sample | G | w | k | a | c² | Ratio | Bound | Joint | Union |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A all | 20.50830 | .36 | 10.60 | 5.958 | 20.02493 | .73400 | .67773 | .960050 | .953200 |
| B all | 17.08737 | .30 | 9.72 | 3.526 | 15.82199 | .79171 | .70251 | .964258 | .953290 |
| A early | 15.53534 | .28 | 9.33 | 2.732 | 14.36864 | .81440 | .70483 | .969448 | .957408 |
| B early | 12.52982 | .10 | 8.68 | .494 | 9.74228 | .95649 | .73970 | .969017 | .953547 |

[Full-precision parameters](calibration.csv) · [All searched candidates](calibration_search.csv) · [Quadrature summary](quadrature_summary.csv) · [Conditional profiles](quadrature_profile.csv) · [Interval bounds](conditional_bounds.csv)

**Calibration with slack.** I chose the buffered and outer quantiles at .955 and .992 for targets .95 and .99. The corresponding joint design targets J were .953 and .9914 and conditional grid targets H were .954 and .9916. The reference shrinkage a is the item-1 cutoff solving (d−3) asinh(c/√a₀) = c√a₀, multiplied by .999 and rounded down to .001. I used that choice as a tuning convention. The tail check below uses a direct triangle inequality.

At b = 0, D² and the inner-centre squared error have marginal laws of sums of independent weighted chi-squares with one degree each, using weights 1+rᵢ² and (1−w)²+w²rᵢ². I split 1−J between marginal failures. For each of 11 allocations in [calibrate.py](calibrate.py) and w from .06 to .58 by .02, I used the resulting quantiles for G and the initial k. Their union bound controls the joint failure without an independence assumption. I increased k as needed to meet H on a conditional grid from 0 to 10 by .1 using 192-node quadrature. I selected the smallest k on this search, added .025 and rounded upward to .01, then checked the selected rules separately. I make no optimality claim for this grid.

For weights vᵢ, [common.py](common.py) evaluates the weighted chi-square CDF as a positive mixture of β times chi-squares with d+2j degrees, β = min vᵢ. Factoring the Gaussian Laplace transform gives mixture generating function ∏ᵢ √(β/vᵢ) [1−(1−β/vᵢ)z]^(−1/2), with the product over entire factors. Coefficients follow by logarithmic differentiation. The code checks remaining mass below 2 × 10⁻¹². These and subsequent numerical checks are double precision.

### Conditional check for arbitrary bias

Condition on Y and rotate the first axis to Y−θ. Set s = ‖Y−θ‖. This is a realized conditional distance, distinct from the simulation bias length ‖b‖. Independence gives X−θ = (z, X⊥) with z standard normal and S = ‖X⊥‖² independently chi-square with d−1 degrees. Write u = s−z, so D² = u²+S. The inner contribution requires

    0 ≤ S ≤ min(G − u², [k − ((1−w)z + ws)²] / (1−w)²).

The outer contribution requires S > G−u² and

    z² + S − 2a + (a² + 2asu)/(u² + S) ≤ c².

For each z this gives an interval by a quadratic inequality. I integrated its chi-square mass and that of the inner interval against the normal density, then averaged the inner contribution at b = 0 over s² distributed as ∑rᵢ²χ²₁,ᵢ. The two zero-bias joint integrals use 384 and 768 nodes with splits at the sphere intersection. They agree within 3 × 10⁻¹¹. The independent union check above also clears both levels.

| Sample, 95% | Refined conditional low | At s | Lower estimate over compact cells | Tail starts |
|---|---:|---:|---:|---:|
| A all | .954371 | 4.677 | .950070 | 156.221 |
| B all | .954969 | 4.699 | .950061 | 92.643 |
| A early | .954263 | 4.682 | .950155 | 72.094 |
| B early | .954371 | 4.903 | .950162 | 15.125 |

The refined values are local numerical minima on the searched range. At very large s the outer coverage tends to its Gaussian calibration. [check_quadrature.py](check_quadrature.py) uses a grid by .025 to 12 and additional points to 100, followed by adaptive scalar integration and local refinement. A 3,072-node Gauss–Legendre cross-check at the refined points differed by less than 0.000001. The conditional reduction accommodates any fixed Y and hence the actual unequal ratios.

I also bounded intervals between grid points. On a rectangle in (s,z), the inner upper endpoint uses the largest squared terms. For the outer event, let H₀ upper-bound a²+2asu and choose U as the minimum u² when H₀ ≥ 0 and the maximum otherwise. Then H₀/(U+S) bounds the fraction above. Use max z² and require S > G−min u². This counts only sure successes in each rectangle. Normal mass beyond ±8 and indeterminate regions earn zero. I refined cells until their lower estimates exceeded p + .00005. For s ≥ √q + max(√G, a/(c−√q)) + .01, the event ‖X−θ‖ ≤ √q forces the outer branch and bounds its shift by c−√q, giving coverage at least p analytically. The compact calculations use floating-point CDFs and arithmetic. **No outward-rounded certificate or formal proof has been produced.**

### Two-prior lower bound at the actual ratios

For a rule honest for all biases with zero-bias probability at least p of coverage and squared radius ≤ x, consider a diffuse N(0,M I) prior on θ independent of the bias. Compare b = 0 with b ∼ N(0,h diag(1+rᵢ²)). In the diffuse limit the two posterior covariance diagonals for θ have entries

    v₀ᵢ = 1 − 1/(1+rᵢ²),      v₁ᵢ = 1 − 1/[(1+h)(1+rᵢ²)].

Let F₀ and F₁ be the weighted chi-square CDFs from these diagonals, and F the ordinary d-degree CDF. A Gaussian assigns maximal mass to a fixed-radius ball at its mean. The event of squared radius ≤ x therefore has null probability at least p/F₀(x). Values F₀(x) < p are impossible. In coordinates (X/√M, diag(1+rᵢ²)^(−1/2)(Y−X)), the two joint Gaussian laws tend in total variation to independent blocks. The first block is common, the second has covariance I or (1+h)I. The likelihood ratio is increasing in squared discrepancy. The smallest alternative event probability at the required null mass thus comes from the central discrepancy ball. Under the alternative, conditional miss probability on this event is at least 1−F₁(x). Taking the diffuse limit gives the necessary inequality

    F( F⁻¹(p/F₀(x)) / (1+h) ) × [1−F₁(x)] ≤ 1−p.

I solved equality for each h, searched 70 geometrically spaced h values from .01 to 20 and refined the best neighborhood. Any single h gives a valid inequality. The reported roots are numerical estimates. For A and B all at 95%, h is 1.48815 and 1.69256, and x is 9.03705 and 7.65318. [audit.py](audit.py) separately used Fourier inversion for the alternative distribution and the weaker null mass p, agreeing at these roots to within 2 × 10⁻⁸ in probability.

## Gaussian screen before observed application

[All 6,144 method-by-level cell results](screen_cells.csv) · [Worst cells, lower limits and decisions](screen_summary.csv) · [Simulation code](screen.py) · [Rule definitions](rules.py)

I used 300,000 independent Gaussian draw pairs in each of 96 cells per configuration, with independent streams across cells. A draw pair is shared across procedures and levels. Each cell uses n = 1, the actual dimension and SE ratios, and θ = 0 by translation. Bias directions are the first coordinate, the equal positive unit vector, and the observed standardized (Y−X)/D. The 32 lengths are 0, .1, .25, .5, .75, 1, 1.5, 2, 2.5, 3, then 3.5 through 6 by .25, then 6.5, 7, 8, 9, 10, 11, 12, 14, 16, 20 and 24. The three zero-length cells are independent replicates.

Each entry below gives the **minimum estimate (lower endpoint)** at the 95% target. I used the lower endpoint of the equal-tailed 95% Clopper–Pearson interval, Beta quantile .025 for parameters (hits, draws−hits+1), with zero at no hits. The CSV also gives the one-sided 95% limit. Both conventions yield the same decisions. Limits are pointwise. They are neither simultaneous bounds over the search nor evidence beyond the grid.

| Rule | A all | B all | A early | B early |
|---|---:|---:|---:|---:|
| Trusted, exact | .94891 (.94812) | .94896 (.94817) | .94879 (.94800) | .94929 (.94850) |
| **Trusted, buffered** | **.95389 (.95314)** | **.95413 (.95338)** | **.95381 (.95305)** | **.95432 (.95356)** |
| **Gated** | **.95397 (.95321)** | **.95507 (.95432)** | **.95396 (.95321)** | **.95386 (.95310)** |
| Precision pool | 0 (0) | 0 (0) | 0 (0) | 0 (0) |
| Test then pool | .01287 (.01247) | .05768 (.05685) | .01635 (.01590) | .06991 (.06900) |
| Bias tolerance | 0 (0) | 0 (0) | 0 (0) | 0 (0) |
| Robust mixture 50% | .03894 (.03825) | .21348 (.21201) | .16147 (.16015) | .52359 (.52180) |
| Robust mixture 80% | .01532 (.01488) | .10239 (.10130) | .06319 (.06233) | .28958 (.28796) |

All four gated minima occurred at length 4.75, in the observed direction for both full samples, the first coordinate for early A and the equal direction for early B. Across the three zero-bias replicates the smallest joint lower limits were .95918, .96287, .96804 and .96846 respectively. Zero counts indicate no hits in that cell. They do not imply a mathematically zero probability.

Under the stipulated screen an exactly nominal Gaussian rule is unlikely to pass even one lower-limit check. Selecting the smallest limit across many cells makes that hurdle stricter. This explains the trusted result. I did not apply any failed rule to the observed data, including a failed comparator whose observed branch might have resembled a trusted rule. The eligibility check in [observed.py](observed.py) precedes all observed-ball calculations.

### How the comparators transfer

1. **Precision pool.** The centre is Xᵢ+(Yᵢ−Xᵢ)/(1+rᵢ²). The squared radius is the p quantile of the weighted chi-square law with weights rᵢ²/(1+rᵢ²). This gives a Euclidean ball in trusted units calibrated at zero bias.
2. **Test then pool.** Use that pool when ∑(Yᵢ−Xᵢ)²/(1+rᵢ²) ≤ q. Otherwise use X with squared radius q. This uses the nominal cutoff at each branch.
3. **Equalization only for tolerance and mixtures.** Set v = max rᵢ² and Y*ᵢ = Yᵢ + √(v−rᵢ²)Zᵢ for fresh independent standard normals. Then Y* has covariance vI, retaining the same bias. This extra randomness is included in every simulation. Equalization preserves the scalar formulas in [single_rules.py](../../item2_sim/single_rules.py). Other approaches to heterogeneous variances may yield different comparators.
4. **Bias tolerance.** Write A = 1/(1+v), V = 1−A. The centre is X+A(Y*−X). Squared radius is V times the p quantile of a noncentral chi-square with d degrees and noncentrality A²q/(4V). This protects a norm bound √q/2 on the bias. The common grid deliberately includes larger biases.
5. **Robust mixtures.** The informative and vague components centred on Y* use variances v and 9, with prior informative probabilities π = .5 or .8. Let t = ‖Y*−X‖² and B = 1/10. The posterior informative log odds are logit(π) + (d/2) log(10/(1+v)) − t(A−B)/2. If the resulting probability is ρ, the centre weight is ρA+(1−ρ)B. Squared radius solves posterior mass p about that centre, using the two noncentral chi-square CDFs for variances 1−A and 1−B and squared mean offsets t(A−B)² times (1−ρ)² and ρ² respectively. This posterior criterion has no general frequentist coverage guarantee.

The mixture code interpolates squared radii on a mesh with spacing at most .006 and geometric refinement where ρ crosses p. For log odds below −42 it uses the limiting vague radius and retains the calculated centre weight. The maximum posterior-tail residual at checked midpoints was below 5 × 10⁻¹⁰. [Transfer tests](transfer_test.log) recover the supplied equal-variance tolerance and mixture procedures at v = 1. Additional direct centre and posterior-mass checks passed on 10,000 new draws per sample at both levels. Neither test gives a rigorous uniform bound on interpolation error.

## Semi-synthetic gain experiment

![Semi-synthetic coverage and size as the retained bias changes](semi_synthetic_gain.png)

[Vector figure](semi_synthetic_gain.pdf) · [Complete semi-synthetic grid](semi_synthetic_gain.csv) · [Semi-synthetic landmarks](semi_synthetic_landmarks.csv) · [Generator](semi_synthetic_gain.py) · [Replay checks](audit_semi_synthetic.log)

**Semi-synthetic design.** Take the base benchmark as θ after standardization. Set the plug-in bias to the aligned auxiliary minus that benchmark in trusted units. Its full length is 22.7071 for A and 13.5532 for B, and 12.3566 and 4.1794 for the corresponding early periods. λ = 1 marks the full estimated bias for each observed auxiliary. λ = 0 removes it. The reference data do not identify true bias. In particular, estimation noise remains in the plug-in vector.

I simulated 50,000 new independent X and Y observations at each of 52 λ values for each sample. The grid includes every .025 from 1 to 0 plus .0025, .005, .01, .015, .02, .03, .04, .06, .07, .08 and .09. The errors follow the same Gaussian model and I set E[Y] = θ + λ times the plug-in bias. Independent streams are used across λ and shared draws across methods. This panel includes all comparators, including those ineligible for observed application.

**Semi-synthetic results for the gated rule at 95%.** “Smaller” counts radii strictly below √q over all draws. The last two columns divide radii by √q and restrict to covered draws.

| Sample | λ | Coverage | Smaller | Median | 95th percentile |
|---|---:|---:|---:|---:|---:|
| A all | 1 | .95780 | .00000 | 1.00885 | 1.00885 |
| A all | .25 | .97376 | .01544 | 1.00885 | 1.00885 |
| A all | .10 | .98916 | .77070 | .73400 | 1.00885 |
| A all | 0 | .99858 | .96034 | .73400 | .73400 |
| B all | 1 | .95964 | .00000 | 1.01010 | 1.01010 |
| B all | .25 | .96702 | .41102 | 1.01010 | 1.01010 |
| B all | .10 | .98878 | .90910 | .79171 | 1.01010 |
| B all | 0 | .99502 | .96418 | .79171 | .79171 |
| A early | 1 | .95968 | .00000 | 1.01066 | 1.01066 |
| A early | 0 | .99264 | .96946 | .81440 | .81440 |
| B early | 1 | .95476 | .15108 | 1.01333 | 1.01333 |
| B early | .50 | .96218 | .80366 | .95649 | 1.01333 |
| B early | 0 | .96988 | .98396 | .95649 | .95649 |

At λ = 1 neither full-period sample yielded a smaller gated ball in 50,000 draws. Early B yielded 7,554. At λ = .10 the full-period chance of a smaller ball rose to 77.07% and 90.91%, while the 95th percentile among covered draws still equalled the outer radius. The semi-synthetic coverage minima over λ for A all, B all, A early and B early were .95296, .95404, .95432 and .95460. These values are descriptive simulation results for the specified paths.

The complete semi-synthetic grid contains coverage and counts, binomial Monte Carlo SE, strict size and joint frequencies, unconditional and covered median and 95th percentile ratios, and buffered-reference alternatives. Quantiles use rank ⌈pn⌉ in the relevant sorted sample. Covered quantiles are blank if no draw covered, which occurred in 523 of 3,328 rows across both levels. Tiny covered samples yield unstable conditional summaries. The upper bound on a proportion's Monte Carlo SE at 50,000 draws is .00224. The stepped figure connects adjacent discrete quantiles at their midpoints.

## Additional 99% results

The same procedure and screen were repeated with a .992 buffered trusted calibration. Only the gated and buffered trusted rules passed. The full CSV files include the 99% results, including every competitor's minimum and lower limit, all five observed scenarios and all centre coordinates. The two figures focus on 95%.

| Sample | Inner ratio | Lower-bound ratio | Joint at zero | Conditional low | Gated minimum (95% lower) | Buffered minimum (95% lower) |
|---|---:|---:|---:|---:|---:|---:|
| A all | .80444 | .75732 | .993550 | .991751 | .99162 (.99129) | .99159 (.99125) |
| B all | .85073 | .78104 | .994343 | .991799 | .99157 (.99124) | .99158 (.99125) |
| A early | .86582 | .78511 | .994400 | .991665 | .99157 (.99124) | .99151 (.99117) |
| B early | .96992 | .81909 | .994447 | .991630 | .99135 (.99102) | .99166 (.99133) |

All four observed gated decisions again used the outer branch, and the base benchmark was inside all eight eligible balls at the printed values. At 99%, early B can switch branches under rounding since the discrepancy range 3.894–5.925 straddles its gate 4.067. Across the eight balls and five scenarios, 20 inclusions can flip. In the **semi-synthetic 99%** panel at λ = 1, the smaller-ball counts were 0, 0, 0 and 15,798 out of 50,000 in the same sample order.

## Reproduction, failures and limits

From this directory run `bash run.sh`, then `sha256sum -c tables.sha256`. The [runner](run.sh) uses the specified Python 3.10.12 environment, NumPy 2.2.6, SciPy 1.15.3 and Matplotlib 3.9.2. It sets CPU-only operation, nice 10, single-threaded BLAS and local temporary/cache paths. At most four worker processes run alongside the driver. The runner uses the existing read-only helpers in item 1 and item 2. No input preparation, external query, or Git operation is needed. I reran the complete workflow and all 13 CSV hashes matched the first production run, as recorded in [reproduce.log](reproduce.log).

- [Calibration log](calibration.log), [quadrature log](quadrature.log), [screen log](screen.log) and [observed log](observed.log) record the production calculations. The preliminary [exploration](explore.py) and [its log](explore.log) used a coarser, maximum-ratio design and are excluded from the production run.
- NumPy default_rng uses integer seed sequences. The screen uses [237310, sample index, direction index, length index], the **semi-synthetic** run uses [237311, sample index, descending λ index], and the extra rule audit uses [237312, d]. Sample order is A all, B all, A early, B early. Indices start at zero. The direction and length order is given above and in the script.
- [Audit log](audit.log) records independent arithmetic checks of the design, lower bounds, counts, eligibility, centres, distances and figures. [Semi-synthetic audit code](audit_semi_synthetic.py) checks counts, conditional quantiles and an independent formula replay at λ = 1. Both PDF figures were rendered and inspected. Figure generation logs are [observed](fig_real.log) and [semi-synthetic](fig_semi_synthetic.log).
- The [initial screen attempt](screen_initial_failure.log) stopped before reporting results because a uniform mixture mesh missed a sharp posterior-quantile transition. I added the local refinement described above and reran with the same seeds. The [initial rounding check](rounding_initial_failure.log) rejected an assumption of a fixed branch across the 99% early-B rounding box. The final code handles both branches. The 95% branch choices are stable throughout their boxes.
- I did not validate the source surveys against microdata, assess survey dependence or SE estimation error, propagate uncertainty in the alignment corrections, fit a rounding model, calibrate for non-Gaussian errors or enforce the [0,1] parameter bounds. I did not prove a global optimum, certify floating-point arithmetic, or establish simultaneous coverage across procedures, dates beyond the retained vectors, samples or levels. The two-prior inequality is derived here and its roots are numerical. The observed benchmark comparisons support no real-data coverage claim.

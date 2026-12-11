# Two auxiliary surveys and vaccine uptake

**The hybrid has no proof of honesty.** In both observed panels it chose the screened union, which kept B and rejected A. The resulting radius was 25.45% of the trusted radius over eight waves and 27.00% over the four early waves. Neither ball contained any of the five benchmark vectors. The exact-pivot hull also missed all five in each panel. The manuscript rule used its trusted-only fallback and contained the central benchmark in each panel. These are descriptive comparisons of rounded survey estimates with an uncertain benchmark. A single realization cannot establish coverage or identify a reliable survey.

The distinction matters in simulation. All four main procedures passed the required 95% Gaussian checks when at least one label was valid. With a common bias of length 2 along the first coordinate, the three procedures that used the auxiliaries had **zero hits in 250,000 draws** in each dimension. In the eight-wave **semi-synthetic** experiment, retaining just 5% of B's estimated bias reduced the screen's simulated coverage from 99.701% to 80.157%, with almost no change in its typical radius.

[Observed figure (PDF)](real_balls.pdf) · [Semi-synthetic figure (PDF)](semi_synthetic_panel.pdf) · [Coverage gate](gate.csv) · [Observed centres](real_centres.csv) · [Semi-synthetic table](semi_synthetic_panel.csv)

## Inputs and assumptions

I verified SHA-256 `432cdeefa85bf145e0452e72f286c19c9c9f07b641de2b64646352d9098761d6` before reading [the prepared CSV](../prepared/vaccine_waves.csv). I read [the preparation script](../prepare_vaccine.py) and used its supplied estimates, standard errors and aligned columns without rebuilding the panel. For each distinct B end date I kept the trusted date with the smallest absolute gap, breaking ties toward the earlier date. This excludes 25 January, 8 February and 8 March. The last exclusion follows from B's 1 March wave already matching 1 March exactly. [Wave selection](wave_selection.csv) records all 11 decisions. The eight retained dates in 2021, in vector order, are 11 January, 1 February, 22 February, 1 March, 22 March, 5 April, 19 April and 10 May. The first four form the panel through 8 March. A uses those same trusted dates.

- The target is the vector of true uptake proportions at the trusted end dates. Divide each coordinate of all three studies by that wave's trusted standard error. Radius and distance refer to Euclidean length in this standardized space. In original units this is an ellipsoid. The effective sample size parameter is 1 throughout.
- The trusted estimate is assumed unbiased. The model also requires one auxiliary to be unbiased **as a vector**. Which label is reliable is unknown. B need not be reliable merely because it survives a screen. A is the Facebook survey and B is Household Pulse. Their supplied date alignment subtracts the change in the administrative benchmark from the trusted date to the auxiliary date. That correction is fixed even when comparing with the four alternative benchmark vectors.
- Gaussian sampling errors are independent across waves within each survey and across surveys. This is an unverified model assumption. Reported standard errors and the alignment adjustments are treated as fixed. The coverage experiments use continuous Gaussian observations. They do not simulate publication rounding, panel dependence, uncertainty in the reported standard errors or error in the date alignment.
- The actual auxiliary-to-trusted standard-error ratios range from 0.05739 to 0.10298 for A and 0.14588 to 0.21111 for B across the eight dates. For label j and wave i with ratio rᵢⱼ, add independent centered Gaussian noise with variance mⱼ² − rᵢⱼ², where mⱼ is the maximum ratio in the panel. Both maxima occur on 11 January in both panels. This gives common covariance diag(1, 0.01060452, 0.04456753). Means are preserved and some auxiliary precision is lost. Simulations first use the actual ratios and then independently add this noise. Observed analyses share one seeded realization across rules and the overlapping dates. [Configuration](configuration.csv) lists each ratio, added standard deviation, realized perturbation and observed direction. This is a randomized rule, so the Gaussian checks average over this extra randomness.

## Procedures and calibration

The implementation follows [the two-auxiliary code](../../item2_sim/two_aux_rules.py) and [the manuscript entry point](../../item2_sim/code/auxiliary_confidence_balls.py). Write T for the standardized trusted data and Zⱼ for the noise-equalized auxiliary. For each putatively valid label, the generalized least-squares centre is Mⱼ = (mⱼ² T + Zⱼ)/(1 + mⱼ²), with per-coordinate variance sⱼ = mⱼ²/(1 + mⱼ²). Let δ be 0.05 for the main analysis.

| Rule | Construction |
|---|---|
| Screened union | Use internal error α = 0.1δ. For each j form Dⱼ = Zⱼ − T and W = Dₖ − Dⱼ/(1 + mⱼ²) for the other label k. Retain j when −DⱼᵀW ≤ Φ⁻¹(1 − α/2) √(1 + mⱼ²) ‖W‖. Enclose the surviving pair balls with squared radii sⱼ times the upper α/2 chi-square cutoff for d degrees of freedom. With no survivors use the trusted centre and upper α cutoff. |
| Exact-pivot hull | Retain both possible labels. Use the pair radius and angular pivots at joint error δ, with individual upper tail 1 − √(1 − δ). Minimize the maximum of the two analytic face losses at Mₐ + x(Mᵦ − Mₐ) by 38 ternary iterations on [−2, 3]. The implementation adds the reference floating-point allowance. |
| Hybrid (no proof of honesty) | Compare the hull at error 0.5δ with the screen at 0.1δ. Return the smaller radius and its own centre, choosing the hull on a tie. |
| Manuscript | The [contact rule](../../item2_sim/code/finite_sample.py) only tests labels for d ≥ 16. The three-column correlated candidate falls back for d < 14 and has a larger cutoff. At d = 8 and 4 the selected candidate is therefore always T, with squared radius `_chi_upper(d, log(12/δ))`. There is no label rejection. |
| Trusted and revealed A or B | Use T with variance 1 or Mⱼ with variance sⱼ, respectively. Multiply by the chi-square quantile for the squared radius. A revealed comparator assumes the named label is valid. It is assessed for eligibility only when that label is unbiased. |

**Calibration margin for comparators.** An exact 95% Gaussian ball is on the boundary of a test requiring a *lower confidence limit* of at least 95%. Before simulating, I specified a 95.25% chi-square cutoff for the three comparators used in the 95% analysis. I also checked the exact 95% versions as separate controls. All six exact-cutoff dimension/rule combinations failed the empirical lower-limit requirement and were excluded from the observed and semi-synthetic results. The known chi-square law remains exact under these Gaussian assumptions. The four main procedures use their stated budgets unchanged. All radius ratios and strict comparisons use the passing trusted comparator at the same dimension and target.

## Coverage checks before application

For each dimension, I drew 250,000 independent Gaussian replicates per cell with zero target by translation equivariance. I reused random numbers across rules, cells and levels within each dimension, so cells cannot be counted as independent evidence. Bias lengths were 0, 0.25, 0.5, 0.75, 1, 1.5, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20 and 24 in trusted-SE units. Directions were the first coordinate, the positive constant unit vector, and each label's observed aligned-minus-trusted vector divided by its trusted standard errors and normalized to unit length. The observed direction uses no benchmark-as-truth assumption.

I applied the shift to A only, B only, or both. In the last series each label has the stated length and its own direction under the observed-direction option. Zero is a repeated clean control. This gives 306 cells per level including repetitions. A hit means squared centre error ≤ squared radius. For k hits in N draws, the gate uses the lower endpoint of the pointwise equal-tailed 95% Clopper–Pearson interval, the 0.025 quantile of Beta(k, N − k + 1) for positive k and zero otherwise. This is stricter than the one-sided 95% limit, also supplied in the CSV. The minimum of the cellwise lower endpoints must reach the target. These intervals are pointwise, with no simultaneous or continuum guarantee.

### In-model results at 95%

Each entry gives the minimum coverage estimate and its lower endpoint in parentheses, in percent. The label columns show the minimum over positive lengths for each bias assignment. The gate also includes the clean cells. All four main procedures passed in both dimensions. The [complete single-bias grid](coverage_single.csv), [separate minima](coverage_minima.csv) and [gate decisions](gate.csv) give counts and minimizing cells.

| Waves | Rule | A biased, B valid | B biased, A valid | Overall minimum including zero |
|---|---|---:|---:|---:|
| 8 | Screened union | 99.4960 (99.4675) | 99.4800 (99.4510) | 99.4800 (99.4510) |
| 8 | Exact-pivot hull | 99.0996 (99.0618) | 99.8272 (99.8101) | 99.0996 (99.0618) |
| 8 | Hybrid (no proof of honesty) | 99.3840 (99.3525) | 99.4788 (99.4498) | 99.3840 (99.3525) |
| 8 | Manuscript | 99.9780 (99.9714) | 99.9780 (99.9714) | 99.9780 (99.9714) |
| 4 | Screened union | 99.5028 (99.4744) | 99.5204 (99.4925) | 99.5028 (99.4744) |
| 4 | Exact-pivot hull | 99.4428 (99.4128) | 99.8748 (99.8601) | 99.4428 (99.4128) |
| 4 | Hybrid (no proof of honesty) | 99.4992 (99.4707) | 99.5184 (99.4905) | 99.4992 (99.4707) |
| 4 | Manuscript | 99.9800 (99.9736) | 99.9800 (99.9736) | 99.9800 (99.9736) |

The eight-wave screen minimum occurs for B biased by length 5 in its observed direction. The hull minimum occurs for A biased by 0.5 on the first coordinate. The manuscript's Gaussian fallback probabilities from the chi-square CDF are 99.9726% and 99.9773% for eight and four waves.

| Waves | Comparator | With margin, estimate (lower), % | Exact cutoff, estimate (lower), % |
|---|---|---:|---:|
| 8 | Trusted | 95.2360 (95.1518) | 94.9800 (94.8937) |
| 8 | Revealed A | 95.2660 (95.1820) | 95.0220 (94.9360) |
| 8 | Revealed B | 95.1864 (95.1018) | 94.9372 (94.8505) |
| 4 | Trusted | 95.2464 (95.1623) | 94.9868 (94.9005) |
| 4 | Revealed A | 95.2832 (95.1994) | 95.0388 (94.9530) |
| 4 | Revealed B | 95.2544 (95.1703) | 95.0196 (94.9336) |

### Both biased, outside the model

In [the separate stress grid](coverage_both.csv), a shift of length 2 on the first coordinate for **each** auxiliary produced 0/250,000 hits for the screen, hull and hybrid (no proof of honesty) in both dimensions. Thus each minimum was 0%, with a 0% lower endpoint and a 0.00148% upper endpoint. With the same length but the two observed directions, the eight-wave screen had 21 hits and the hull had none. Common shifts can keep the auxiliaries close to each other while both are far from truth. Trusted-only procedures were unchanged across shifts. The manuscript minima were 99.9780% (99.9714%) and 99.9800% (99.9736%). This stress test does not enter the model-based gate. When an assumed-valid revealed label is actually biased, that comparator can likewise miss on every draw.

## Observed balls at 95%

[Figure 1](real_balls.png) shows the relative radii and all five benchmark decisions. The table gives the radii in trusted-SE units and the distance to the central benchmark. Inclusion requires distance ≤ radius. Shifts multiply the base benchmark by the stated relative factor. [Observed balls](real_balls.csv), [screen statistics](real_screen.csv) and [distances for all scenarios](real_scenarios.csv) retain full precision. All decisions use the printed trusted estimates, which can differ from unrounded values by 0.005.

| Waves | Rule | Label action | Radius | Base distance | −10% | −5% | Base | +5% | +10% |
|---|---|---|---:|---:|---|---|---|---|---|
| 8 | Trusted | Unused | 3.9574 | 4.3259 | No | No | No | Yes | No |
| 8 | Trusted + A | Assume A | 0.4054 | 21.1447 | No | No | No | No | No |
| 8 | Trusted + B | Assume B | 0.8174 | 13.1650 | No | No | No | No | No |
| 8 | Screened union | Keep B, reject A | 1.0072 | 13.1650 | No | No | No | No | No |
| 8 | Exact-pivot hull | Retain both | 5.3693 | 16.7869 | No | No | No | No | No |
| 8 | Hybrid (no proof of honesty) | Screen, keep B | 1.0072 | 13.1650 | No | No | No | No | No |
| 8 | Manuscript | Unused | 5.4188 | 4.3259 | No | No | Yes | Yes | Yes |
| 4 | Trusted | Unused | 3.1003 | 2.5643 | No | Yes | Yes | Yes | No |
| 4 | Trusted + A | Assume A | 0.3176 | 9.4500 | No | No | No | No | No |
| 4 | Trusted + B | Assume B | 0.6404 | 4.0455 | No | No | No | No | No |
| 4 | Screened union | Keep B, reject A | 0.8371 | 4.0455 | No | No | No | No | No |
| 4 | Exact-pivot hull | Retain both | 3.1982 | 6.5802 | No | No | No | No | No |
| 4 | Hybrid (no proof of honesty) | Screen, keep B | 0.8371 | 4.0455 | No | No | No | No | No |
| 4 | Manuscript | Unused | 4.6617 | 2.5643 | Yes | Yes | Yes | Yes | Yes |

At the 2.8070 screen cutoff the A and B statistics were 16.4395 and −7.0601 for eight dates, and 8.8986 and −3.5912 for four. The two pair centres were 9.7937 and 5.4455 units apart, respectively. The screen picked the closer-looking label while the hull allowed both centres. The hull's radius exceeded the trusted radius by 35.68% for eight dates and 3.16% for four. Neither procedure guarantees that the best-looking label is actually valid.

**Centre coordinates in percent uptake**, in the date order above, are shown below. T also gives the manuscript centre. Mᵦ gives the revealed-B, screen and hybrid (no proof of honesty) centres. Use the first four entries of T, Mₐ and Mᵦ for the early panel. The hull is recomputed for each dimension. [Centre coordinates](real_centres.csv) also gives standardized values and offsets from T.

*[Table of centre coordinates by date omitted from the public copy: it repeats survey estimates wave by wave.]*

**Rounding and randomization.** The maximum rounding displacement on 11 January is 0.8515 trusted SE. Holding standard errors fixed, the exact range of the trusted-centre distance to the base vector is 3.3170–5.4360 over eight dates and 1.5305–3.6308 over four. For each absolute standardized difference aᵢ and rounding bound uᵢ = 0.005/SEᵢ, these extrema are the norms of max(aᵢ − uᵢ, 0) and aᵢ + uᵢ. Both ranges straddle the corresponding trusted radius. The eight-wave range also crosses the manuscript radius.

[Observed sensitivity checks](real_sensitivity.csv) evaluate all 256 and 16 rounding-box corners with the noise fixed, then separately redraw the augmentation 20,000 times with printed estimates fixed. In both checks the screen always kept B alone, and none of the auxiliary-centred balls included any benchmark scenario. The early hull was smaller than trusted on 3.16% of augmentation redraws. The corner counts have no probability interpretation and do not certify all interior points for nonlinear rules. These are sensitivity checks on fixed data, without sampling new surveys.

## Semi-synthetic panel at 95%

**Semi-synthetic design.** Treat the central administrative benchmark as truth for this experiment alone. Compute each fixed estimated bias from the original aligned auxiliary minus that benchmark, divided by the trusted standard errors. The A and B bias norms are 21.3106 and 13.5532 for eight dates, and 9.5507 and 4.1794 for four. Hold A fixed and multiply B's bias by λ, from 1 to 0. Only λ = 0 satisfies the label promise. This construction treats the plug-in bias vectors as known, without estimating their uncertainty. See [semi-synthetic inputs](semi_synthetic_biases.csv).

I used 100,000 new Gaussian replicates per λ and dimension, sharing noise across λ and methods. The 33-point grid combines increments of 0.05 from 0 to 1, increments of 0.01 through 0.10, and 0.125, 0.175, 0.225 and 0.275. Each draw includes fresh errors from all three studies and the independent variance equalization. Comparing centres to zero after subtracting the benchmark is equivalent to adding truth back before checking containment. The probability of a smaller ball counts strict radius improvement over the passing trusted ball. The ratio is radius divided by trusted radius, without squaring.

**Semi-synthetic results.** The hybrid has no proof of honesty. It selected the screen on every draw in this panel, so the screen columns describe both procedures. [Figure 2](semi_synthetic_panel.png) plots the whole grid. The [semi-synthetic table](semi_synthetic_panel.csv) includes counts, pointwise 95% Monte Carlo intervals, joint coverage and improvement, mean ratios and Monte Carlo errors, ratio quantiles and branch frequencies.

| Semi-synthetic waves | λ | Screen coverage | Screen P(smaller) | Screen median ratio | Hull coverage | Hull P(smaller) | Hull median ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| 8 | 1 | 0% | 100% | 0.255 | 0% | 0% | 1.369 |
| 8 | 0.10 | 2.093% | 99.998% | 0.255 | 0.203% | 0% | 2.631 |
| 8 | 0.05 | 80.157% | 99.969% | 0.255 | 53.665% | 0% | 2.708 |
| 8 | 0 | 99.701% | 99.751% | 0.255 | 99.875% | 0% | 2.785 |
| 4 | 1 | 0% | 100% | 0.270 | 0% | 10.876% | 1.046 |
| 4 | 0.10 | 94.292% | 99.944% | 0.270 | 87.539% | 0% | 1.615 |
| 4 | 0.05 | 99.095% | 99.863% | 0.270 | 98.290% | 0% | 1.647 |
| 4 | 0 | 99.743% | 99.745% | 0.270 | 99.911% | 0% | 1.679 |

At λ = 0 the screen both covered and improved in 99.480% and 99.527% of semi-synthetic draws for eight and four waves. The eight-wave screen's 95% Monte Carlo interval for coverage was 99.665–99.734% at λ = 0 and 79.908–80.404% at λ = 0.05. Zero hits in 100,000 draws has a 95% upper endpoint of 0.00369%. Across λ the manuscript covered in 99.974% and 99.979% of draws with radius ratios 1.369 and 1.504. Trusted coverage was 95.238% and 95.170%. Revealed B covered in 95.205% and 95.166% at λ = 0, with a radius ratio of 0.207. Revealed A covered in zero draws throughout, with ratio 0.102. These are conditional simulation results under the specified plug-in biases.

## Supplementary 99% target

The [99% gate](level99/gate.csv) repeats the full design with δ = 0.01 and 99.1% comparator cutoffs. The exact 99% comparators again failed the pointwise lower-limit screen and were excluded. Minimum estimates and lower endpoints under the label promise were as follows.

| Rule | 8 waves, % | 4 waves, % |
|---|---:|---:|
| Screened union | 99.8888 (99.8749) | 99.8968 (99.8834) |
| Exact-pivot hull | 99.8464 (99.8303) | 99.9332 (99.9223) |
| Hybrid (no proof of honesty) | 99.8888 (99.8749) | 99.8968 (99.8834) |
| Manuscript | 99.9964 (99.9932) | 99.9972 (99.9942) |

All four passed. The [observed 99% figure](level99/real_balls.pdf) again shows B retained alone by the screen and all benchmark scenarios excluded by the auxiliary-centred balls. The screen's observed radius ratios were 0.242 and 0.251. The early hull ratio was 0.898. In the [99% semi-synthetic panel](level99/semi_synthetic_panel.pdf), at λ = 0 the eight-wave screen covered in 99.941% of draws and improved in 99.947%. At λ = 1 it had zero hits. The [99% semi-synthetic CSV](level99/semi_synthetic_panel.csv) gives all results. Files under `level99/` use the main analysis's naming and pointwise 95% interval convention.

## Verification, limits and reproduction

- The [preflight log](verify_rules.log) checks the accelerated hull, screen and hybrid (no proof of honesty) against the reference on 2,000 artificial examples per dimension, including coincident pairs. The largest absolute squared-radius discrepancy at 95% was below 4 × 10⁻¹³, with identical hit decisions. Direct manuscript calls on 100 examples per dimension and both observed panels confirmed the trusted candidate. The implementation uses ordinary floating point.
- [Validation](validate.log) checks the prepared alignments, grid, hit counts, comparator eligibility, every observed centre and scenario distance, and replays all 250,000 draws at each distinct main-rule minimum. It checks simulated second moments after variance equalization. This verifies the noise generator, leaving independence in the actual surveys unverified.
- I corrected a reversed beta parameter order in the initial upper confidence endpoints. [Recalculation from hit counts](refresh_intervals.log) checked both endpoints with SciPy's exact binomial test. The estimates, lower endpoints and decisions were unchanged. The [semi-synthetic checks](validate_semi_synthetic.log) verify all 462 rows per level and compare the trusted and revealed comparators with central or noncentral chi-square probabilities. At 95% the largest discrepancy was 2.32 Monte Carlo standard errors, with a floor of one hit per 100,000 on that scale. The [99% checks](level99/validate_semi_synthetic.log) also passed.
- The grids cannot prove uniform coverage, validate the label promise, or establish that the benchmark is true. I did not check every direction or relative bias magnitude, alternative matching rules, correlated or non-Gaussian errors, uncertainty in the benchmark-based alignment, or all joint combinations of rounding and noise. The real panel is one realization and the two time windows overlap.
- Run `bash run_all.sh` from this folder at ordinary starting priority. The wrapper sets nice 10, four simulation workers, single-threaded BLAS, CPU only, no Python bytecode, local temporary/cache directories and `python`. It compiles [the hull kernel](hull.cpp) locally and runs the 95% and 99% workflows in sequence. [Shared code](experiment.py), [coverage](coverage.py), [observed analysis](real.py) and [semi-synthetic simulation](semi_synthetic.py) contain the formulas. Each stage has its own log. No raw surveys are rebuilt.
- NumPy's default generator uses seed components (2026121002, d) for the grid with 25,000-draw batches, 2026121003 for observed augmentation, 2026121004 for augmentation sensitivity and (2026121005, d) for the semi-synthetic panel. The reference checks append 91 to the grid seed components and the second-moment check appends 777. The implementation versions and cutoffs are recorded in the preflight logs.

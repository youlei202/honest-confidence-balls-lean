"""Compose the single opening table and calibration table from the checked CSVs."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import *
rs=read('paired_results.csv')
def fmt(r,col,g=False):
    p='gauss_' if g else ''
    key='paired_se' if col=='paired_diff' else col+'_se'
    v=float(r[p+col]);se=float(r[p+key])
    if col=='covered_median':return f'{v:.4f}±{se:.4f}'
    if col=='paired_diff':return f'{v*100:+.3f}±{se*100:.3f}'
    return f'{v*100:.3f}±{se*100:.3f}'+('†' if col=='coverage' and int(r[p+'flag3']) else '')
def pair(r,col):
    return fmt(r,col)+'<br>'+fmt(r,col,True)
def key(r):
    return (r['source'],r['mult'],r['n'],r['covariance'])
names={'census':('Census','Prediction'),'corrected':('Sensors','Corrected'),'raw':('Sensors','Raw')}
tr={key(r):r for r in rs if r['method']=='trusted'}
main=['# Exactly capped confidence sets with one auxiliary source','',
      'Each numeric pair shows **finite-frame resampling first** and **Gaussian prediction second**, each ± one Monte Carlo SE. Coverage and joint probabilities are percentages. Δ is gated minus trusted coverage in percentage points. The median is the gated radius divided by the trusted radius among covered draws. † flags coverage more than three SE below 95%. Eligibility uses the resampled trusted estimate alone.','',
      '| Dataset | Auxiliary | m/n | n | B_W | Covariance | Eligibility | Trusted % | Gated % | Paired Δ (pp) | Smaller and covered % | Covered median |',
      '|---|---|---:|---:|---:|---|---|---:|---:|---:|---:|---:|']
for mode in ['known','estimated']:
    for r in rs:
        if r['method']!='gated' or r['covariance']!=mode:continue
        s,t,n,c=key(r)
        line=[*names[s],t,f'{int(n):,}',f"{float(r['B_W']):.3f}",c.title(),
              'Eligible' if int(r['eligible']) else 'Normal approximation inadequate',
              pair(tr[key(r)],'coverage'),pair(r,'coverage'),pair(r,'paired_diff'),pair(r,'joint'),pair(r,'covered_median')]
        main.append('| '+' | '.join(line)+' |')
assert len(main)==46
head='\n'.join(main)
cal=['| Auxiliary | m/n | SE ratios | G | w | k | √(k/q) | Joint at zero | Compact minimum | At s | Lower ratio |',
     '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
for s,t in DESIGNS:
    p=calibration(s,t)
    g=next(x for x in read('geometry.csv') if x['source']==s and int(x['mult'])==t)
    cal.append(f"| {names[s][1]} | {t} | {float(g['min_ratio']):.4f}–{float(g['max_ratio']):.4f} | {p.G:.6f} | {p.w:.2f} | {p.k:.2f} | {p.inner_ratio:.6f} | {p.joint0:.7f} | {p.compact_min:.7f} | {p.at_s:.4f} | {p.lower_ratio:.6f} |")
body=r"""
All 20 prespecified cells appear twice, first with known covariance and then with covariance estimated in each replicate. The Gaussian prediction for the latter includes covariance estimation. Each row uses 100,000 finite-frame replicates and 1,000,000 Gaussian replicates. The 94.5% eligibility threshold and the three-SE flag answer different questions. Rounding of displayed numbers never affects either decision.

[All three methods with Gaussian results alongside](paired_results.csv) · [Counts and errors in long form](counts.csv) · [Gated results only](gated_results.csv) · [Calibration](calibration.csv)

## Findings within the prespecified cells

**The census prediction yielded a substantial size reduction.** With known covariance all eight census cells were eligible. At m/n = 20, as n rose from 500 to 5,000, the average radius ratio went from 0.74968 ± 0.00018 to 0.76692 ± 0.00027. The paired coverage advantage went from +4.319 ± 0.064 to +3.468 ± 0.062 percentage points. The corresponding Gaussian predictions were +4.342 ± 0.020 and +3.528 ± 0.020 points. The smaller-and-covered frequency declined from 94.518 ± 0.072% to 87.263 ± 0.105%. Even the first frequency is below the 95% zero-bias requirement. These frame biases are nonzero.

At m/n = 1 the reduction was smaller. At n = 5,000 the mean ratio was 0.86216 ± 0.00010, the paired advantage was +2.129 ± 0.053 points and the model predicted +2.171 ± 0.017 points. With estimated covariance, only the two census settings at n = 5,000 were eligible. Both have trusted-only coverage 94.712 ± 0.071%, above 94.5% yet flagged against 95%. At m/n = 20 their estimated-covariance comparison gave +3.977 ± 0.065 points against a Gaussian +3.588 ± 0.020. At m/n = 1 it gave +2.494 ± 0.055 against +2.199 ± 0.017. Gaussian predictions do not fully describe these differences.

![Census resampling and Gaussian predictions for both sample-size ratios](census.png)

[Vector census figure](census.pdf)

**The corrected sensor's gain declined as its standardized bias grew.** With known covariance, the eligible settings were n = 1,000, 2,000 and 5,000. At m/n = 20 the gate opened on 75.984 ± 0.135%, 51.863 ± 0.158% and 7.102 ± 0.081% of draws. The smaller-and-covered frequencies were 74.495 ± 0.138%, 49.156 ± 0.158% and 3.782 ± 0.060%. The corresponding paired advantages were +3.278 ± 0.070, +1.678 ± 0.078 and +0.533 ± 0.083 points. The first exceeds its Gaussian prediction of +2.788 ± 0.022 points by about 0.49 point. At n = 5,000 the m/n = 1 design still entered its less aggressive inner branch on 46.449 ± 0.158% of draws. Its mean radius ratio was 0.93894 ± 0.00021, compared with 0.98142 ± 0.00021 at m/n = 20. Multipliers have separately calibrated gates and weights.

**The raw sensor gave no observed size gain.** In every eligible raw-sensor cell the inner count was 0/100,000, with empirical SE zero. The outer branch still moves the centre. At n = 1,000 the paired change was +0.113 ± 0.025 point, versus a Gaussian +0.236 ± 0.008. At n = 5,000 it was +0.027 ± 0.018, versus +0.046 ± 0.006. The n = 1,000 known-covariance trusted coverage of 94.718 ± 0.071% and gated coverage of 94.831 ± 0.070% illustrate why the paired comparison and the absolute flags are both reported.

**Limits of the sensor comparison.** Known-covariance sensor coverage for the trusted ball at n = 500 was 94.440 ± 0.072%. The prescribed eligibility boundary is less than one SE away, but the point estimate puts all three settings below it. With estimated covariance every sensor cell is ineligible. Trusted coverage ranged from 80.643 ± 0.125% at n = 500 to 93.641 ± 0.077% at n = 5,000. No conclusions about the gated rule are drawn from any ineligible row. The published sensor correction was fitted on the same release with withholding. Its small bias is partly in-sample.

![Sensor resampling and Gaussian predictions for corrected and raw sources run separately](sensors.png)

[Vector sensor figure](sensors.pdf)

**Precision pooling was vulnerable to proxy bias.** All 20 known-covariance and all 20 estimated-covariance resampling coverage estimates for pooling were flagged. For example, known-covariance census pooling at m/n = 20 covered 73.654 ± 0.139% at n = 500 and 0/100,000 at n = 5,000, with empirical SE zero in the latter. Its constant standardized radius ratio there is 0.20059. The Gaussian calibration is for zero bias only. A zero count in this report does not establish zero probability.

## Frames, targets and covariance

The [frame loader](frame.py) verifies both hashes before parsing. I read only data arrays and CSV fields in isolated Python, with pickle disabled. The external archive was left unopened.

- **Census.** The file `sources/acs_ppi/census_healthcare.npz` has SHA-256 `86b01e52488e0415c04ad0c817ebceacb20903eb3dbf419548b89559d544e535`. All 318,215 rows were retained. Targets are private-insurance reporting rates from Y. The proxy is the unthresholded frozen probability Yhat. Income X[:,0] uses edges of 10, 20, 30, 40, 50, 65, 80, 100 and 150 thousand, with equality in the higher band.
- **Sensors.** The file `sources/purpleair/withheldfinaldataset_Fig7.csv` has SHA-256 `b58140ecf0b6d4cae0e853d078b786af4f10375961bda17c2b36c93b62b4d7a7`. Of 12,430 rows, 12,413 were complete on State, ID, Date, PM25FM, PM25cf1 and PM25PAcor_withholding. Averaging the three readings within State, ID and Date produced 9,692 keys. Keeping states with at least 120 keys gave 9,368 units in AK, AZ, CA, IA, KS, NC, OK, VT, WA and WI. The ten targets are state means of the regulatory monitor PM25FM. Corrected and raw proxy readings enter separate one-source experiments.

Both measurements exist on each unit. The design deliberately ignores this pairing. Each replicate samples n trusted units and independently m auxiliary units, each uniformly with replacement. Random overlaps are allowed. The pool's trusted group means define the truth. The exercise does not test paired estimators or a superpopulation model for national insurance or air quality.

For group j with known frame share pⱼ the per-draw contribution vector has the observed value divided by pⱼ at j and zeros elsewhere. Estimates average these vectors over the whole sample, without division by the random number in the group. With μ the vector of group means, the per-draw covariance is the diagonal second-moment matrix minus μμᵀ. I used divisor N for the full-frame with-replacement law. The preparatory reference used the sample covariance with divisor N−1. [Geometry](geometry.csv) records both bias lengths. Scaling both covariance matrices by the same factor leaves their generalized eigenvalues unchanged. The smallest expected trusted group counts at n = 500 are 27.44 for the census and 6.67 for sensors. The most negative trusted correlations are −0.1092 and −0.2594.

Let T and F be the trusted and proxy per-draw covariance matrices. Choose W with WᵀTW = I and WᵀFW = diag(λ). For t = m/n, transformed estimates are √n Wᵀ times their sample means, with covariance I and diag(λ/t). The transformed bias is √n Wᵀ(μ_proxy − μ_trusted), of norm B_W. The same vector of SE ratios √(λ/t) applies for every n at that t. The opening table reproduces the specified bias sweep. The confidence set with centre C and radius R in transformed coordinates is **an ellipsoid on the original scale**, defined by ‖√n Wᵀθ − C‖ ≤ R. A single physical-unit radius would be misleading.

[Group counts, shares, means and biases](frame_groups.csv) · [Eigenvalues, ratios and bias components](coordinates.csv) · [T, F and W](matrices.csv)

## Calibration fixed before any resampling

The outer squared radius and the trusted squared radius are both q = χ²₁₀(.95) = 18.307038053275146 to displayed precision. The mathematical definition uses the quantile. There is no buffer. The outer coefficient a = 5.163 is below the item-1 cutoff 5.1684417934. For transformed estimates X,Y, put D² = ‖Y−X‖².

- If D² ≤ G, the centre is X + w(Y−X) and the squared radius is k.
- Otherwise the centre is X + min(1,a/D²)(Y−X) and the squared radius is q.

All five calibrations have k < q and G > a. No fallback was needed. The conditional minimum in the table is for 0 ≤ s ≤ 16, with s = ‖Y−θ‖ in transformed coordinates. Over the unbounded range the infimum is .95 in the limit as s tends to infinity. A fixed positive margin on that entire range would contradict the exact cap.

CALIBRATION_TABLE

The last column is my two-prior derivation from part 1 applied to the actual ratio vector. It has not received an independent mathematical review. Calibration, quadrature and lower-bound numbers are deterministic numerical calculations with no Monte Carlo error.

[Full calibration CSV](calibration.csv) · [Search candidates](search.csv) · [Conditional profile](conditional_quadrature.csv) · [Compact interval bounds](conditional_envelopes.csv) · [Tail constants](cap_checks.csv) · [Pre-resampling hashes](locked_design.sha256)
"""
body+=r"""
### Conditional coverage and joint success

[calibration.py](calibration.py) adapts the part-1 conditional integral. Conditional on the auxiliary observation, rotate so Y−θ is s times the first axis. The trusted error has axial coordinate z ∼ N(0,1) and independent squared perpendicular norm S ∼ χ²₉. Put u = s−z. The inner success condition is

    0 ≤ S ≤ min(G − u², [k − ((1−w)z + ws)²] / (1−w)²).

On the outer branch S > G−u², and success requires

    z² + S − 2a + (a² + 2asu)/(u² + S) ≤ q.

Multiplying by u²+S yields a quadratic interval in S. The code integrates the two chi-square masses over z. At zero bias the mixing variable s² is a weighted sum of ten independent χ²₁ variables with weights rᵢ² = λᵢ/t. The gate probability uses weights 1+rᵢ². For weights vᵢ the positive gamma expansion uses β = min vᵢ and mixture components βχ²₁₀₊₂ⱼ. The probability generating function of the mixture index is the product of √(β/vᵢ) / √(1−(1−β/vᵢ)z) over i. Residual mass below 2 × 10⁻¹² is checked numerically.

I fixed a by multiplying the root of 7 asinh(√(q/a₀)) = √(qa₀) by .999 and rounding down to .001. The search used 17 zero-bias gate probabilities from .95055 to .999 and weights .02 through .53 by .01. The design targets were .9508 conditional coverage on a grid from 0 to 13 by .06 and .9504 joint success at zero. For each candidate I increased k until both tests passed when possible. I selected the smallest grid result, added .012 in squared-radius units and rounded up to .01 before the separate numerical checks. This procedure does not establish global optimality.

The zero-bias joint integrals with 384 and 768 nodes agree to within 10⁻⁹. The conditional profile uses 1,536 Gauss–Legendre nodes on [−8,8] and s steps of .025 through 16. I refined the minimum with adaptive scalar quadrature on [−9,9] and checked it against 4,096 nodes to within 0.000001. The reported compact minimum is the refined numerical value. In [verify_cap.py](verify_cap.py) I separately covered the whole interval [0,16] by subdividing rectangles in (s,z), giving zero credit to ambiguous parts of the gate and to |z| > 8. I used the largest possible squared terms for the inner constraint. For the outer fraction I upper-bounded its numerator, divided by the smallest possible denominator if that bound was nonnegative and by the largest otherwise. I used the largest z², imposed S > G−min u² and integrated only the resulting sure-success interval. Each accepted s strip had a lower estimate above **.9501**. The checks use floating point with no outward rounding.

### Why the exact cap requires a separate tail check

This adapts the [item-1 reference-sphere argument](../../item1_rule/certificate/TAIL.md) to d = 10 and conditioning directly on Y. I use the reference-coverage monotonicity from the proof of Hwang and Casella's Theorem 3.1 as recorded there and in the [item-1 audit](../../item1_rule/independent_check.md). I have not independently audited that theorem. Let H(s) be conditional coverage using the positive-part Stein centre everywhere. For a below the root, H is nonincreasing above √q. Replacing that reference by the inner rule can lose at most the gate probability.

For completeness, the large-s calculation uses h = 1/s and a trusted standard normal vector z integrated over the fixed ball ‖z‖ ≤ √q after inverting radial shrinkage. Put B = 1+2hz₁+h²‖z‖² and τ = 2ah²/[B(1+√(1+4ah²/B))]. The density multiplier including the inverse Jacobian is

    (1+τ)¹⁰/(1+2τ) × exp[−τ(z₁/h + ‖z‖²) − τ²B/(2h²)].

Its integral is even in h. The constant term is .95 and the quadratic coefficient is K = a(8−a/2) exp(−q/2) (q/2)⁵/120 = 1.58568748. This follows by expanding τ = ah²−2az₁h³+O(h⁴) and integrating z₁² over the ball using the χ²₁₂ CDF. For complex |h| ≤ .01, √q < 4.3 gives |B−1| < .09 and |τ| ≤ 12|h|². The multiplier is analytic after removing the singularity at zero, with modulus below 4 by the triangle inequality. Cauchy's estimate bounds the remainder by 4(100/s)⁴/[1−(100/s)²]. At and above M = 100,000 this costs at most 0.040001/s². Hence H(s) ≥ .95 + 1/max(M,s)² for s ≥ 16 by monotonicity. The gate implies z₁ ≥ s−√G, so its probability is at most exp[−(s−√G)²/2]. At 16 this is below 8 × 10⁻²¹ for all five gates, and multiplication by max(M,s)² preserves a decreasing bound thereafter. This tail argument and the compact numerical checks support the Gaussian calculation. They do not certify it in formal arithmetic or imply a sampling guarantee for the two non-Gaussian frames.

### Lower bound used for comparison

For the zero-bias joint radius problem take a diffuse Gaussian prior on θ and compare b = 0 with b ∼ N(0,h diag(1+rᵢ²)). In the diffuse limit the posterior covariance diagonals are v₀ᵢ = 1−1/(1+rᵢ²) and v₁ᵢ = 1−1/[(1+h)(1+rᵢ²)]. Let F₀,F₁ be the corresponding weighted chi-square CDFs and F the χ²₁₀ CDF. If x is sufficient squared radius for .95 joint success at zero bias, the event R² ≤ x has null probability at least .95/F₀(x) by maximal posterior mass at the posterior mean. For the two Gaussian laws the diffuse common location separates from the standardized discrepancy in the limit. That discrepancy has covariance I or (1+h)I, so the smallest alternative probability for this event is bounded below by the probability of a central discrepancy ball. Conditional miss probability on the event under the alternative is at least 1−F₁(x). A necessary condition is therefore

    F(F⁻¹(.95/F₀(x)) / (1+h)) × (1−F₁(x)) ≤ .05.

I solved equality in x over 70 logarithmically spaced h values from .01 to 20 and refined the best neighborhood. The table reports √(x/q). This is a numerical two-prior bound for the Gaussian problem with these known ratios. It places no lower bound on the observed radius in a particular resample.

## Measurement and accounting

**Full-frame and estimated coordinates.** In the primary run the full-frame matrices are fixed. In the secondary run each independent sample supplies its own unbiased sample covariance with divisor n−1 or m−1, computed from sums and diagonal second moments of the contribution vectors. I use the Cholesky factor of the estimated trusted covariance to whiten, then diagonalize the corresponding estimated auxiliary covariance divided by t. The gate, inner weight, both radii and shrinkage coefficient stay fixed. The auxiliary covariance determines the ratios used in calibration and pooling. Conditional Gaussian coverage for fixed parameters only requires the trusted law and independence from the auxiliary. With this scalar-weight radial gate, changing the auxiliary eigenbasis alone amounts to a rotation and cancels from the gated decision and coverage. Replacing the trusted metric with its estimate changes the law and removes the known-covariance guarantee.

**Singular samples.** There were 129/100,000 sensor draws at n = 500 with singular trusted covariance. The transformed secondary set is undefined there. I used no ridge, redraw or substitute covariance. All three secondary methods record no report, counted as no coverage, no smaller set and no joint success in the all-attempt probabilities. Means of radius ratios use reported sets only. Conditional coverage among reported sets is also in the CSV. For trusted-only it was 80.747 ± 0.125% compared with 80.643 ± 0.125% over all attempts. The eligibility decision is unchanged. In the corrected m/n = 1 arm the auxiliary sample covariance was singular in 125 draws at n = 500 and one at n = 1,000. With an invertible trusted metric, zero auxiliary eigenvalues are allowed. Negative roundoff close to zero was clipped to zero. No sample was removed from the known-covariance measurement.

**Comparator.** With diagonal auxiliary variances vᵢ in trusted units the precision-pool centre is Xᵢ + (Yᵢ−Xᵢ)/(1+vᵢ). At zero bias the squared-error quantile is the .95 quantile of ∑[vᵢ/(1+vᵢ)]Zᵢ² for independent standard normals. The known-covariance implementation uses the gamma mixture. The estimated implementation plugs in each replicate's variances and recomputes the quantile. [pool.py](pool.py) and [quantile.cpp](quantile.cpp) invert the survival function numerically. After scaling the largest weight to one, the upper-tail integral uses the imaginary part of exp(−qx) times the moment generating function divided by x, with differential dx/π on x = .165 + (1+i)u, u ≥ 0. This is a deformation of the upper half of the vertical inversion contour into the first quadrant. Gauss–Legendre integration and safeguarded Newton steps give the root. An alternate contour and denser nodes, equal-weight ranks 1 through 10, and 100 independent comparison vectors against the gamma expansion were checked. The latter maximum absolute quantile difference was below 2 × 10⁻¹¹. The code also checks selected actual replicates, including extreme estimated weights, with the finer contour. See [numerical checks](quantile.log).

**Gaussian prediction.** In true generalized coordinates the two mean errors are independent N(0,I) and N(√n Wᵀ(μ_proxy−μ_trusted), diag(λ/t)). Each mean draw is used for both covariance settings. For the secondary prediction, independent Bartlett factors generate the exact Gaussian sample covariance laws with n−1 and m−1 degrees of freedom. I repeated whitening and diagonalization. This gives a like-for-like Gaussian comparison for the estimated case. The Gaussian trusted-only probability is .95 for the known metric. With estimated metric it is the F₁₀,ₙ₋₁₀ CDF at q(n−10)/[10(n−1)]. The maximum absolute discrepancy from these references was 2.08 model Monte Carlo SE across all rows, as recorded in [Gaussian trusted checks](gaussian_trusted_check.csv).

**Error estimates and flags.** All methods use the same observations in a replicate. Coverage, strict size reduction, joint success and entry into the inner branch are counts divided by all attempts. Only the gated method has an inner branch. Its inner count equals its strict-size count. For a proportion p̂ based on N attempts the reported Monte Carlo SE is √[p̂(1−p̂)/N]. The coverage flag is p̂ + 3 SE < .95. Eligibility is the separate condition p̂_trusted ≥ .945 within each covariance setting. For the paired difference I used indicators gated hit minus trusted hit. With u gained hits and v lost hits, Δ = (u−v)/N and SE = √[(u+v−NΔ²)/(N(N−1))]. The CSV also includes paired pooling differences.

The mean ratio SE is the sample standard deviation divided by the square root of the number reported. For covered draws the median and 95th percentile use the empirical order statistic at rank ⌈pN_covered⌉. The accompanying SE uses the conditional empirical bootstrap distribution of that order statistic, evaluated by beta CDF differences, truncating tails with negligible mass. This describes Monte Carlo variability on the observed discrete distribution. Quantiles of two-point rules can jump near the threshold, and their bootstrap SE can round to zero away from it. Empty covered sets yield blank quantiles. For example, at census n = 500 and m/n = 20 with known covariance, the covered 95th percentile was 0.73649 ± 0.00959 in resampling and 1.00000 ± 0.13166 in the Gaussian simulation. Interpret that boundary using the joint frequency and counts. All errors quantify simulation noise conditional on the fixed inputs. They omit frame uncertainty and multiplicity.

## Reproduction, failures and scope

Run `bash run.sh --replay` here to build the two local numeric helpers, recompute the geometry, calibrate, check and hash the design, draw the samples, measure all cells, run the audits and figures, and verify the resampling and measurement replay. The shorter `bash run.sh` checks output hashes without a second simulation. [run.sh](run.sh) sets single-threaded BLAS, CPU only, local caches and nice 10, with four worker processes in a parallel stage. Python is `python -I -B`. The runs used Python 3.10.12, NumPy 2.2.6 and SciPy 1.15.3.

- [draw.py](draw.py) and [accumulate.cpp](accumulate.cpp) use NumPy default_rng integer draws and collect sums and squared sums by group. The seed sequence is [238201, dataset index, block index, stream]. Dataset indices 0 and 1 denote census and sensors. There are 20 blocks of 5,000 replicates, numbered from zero. Stream 0 is trusted and stream 1 auxiliary. Prefixes of the two independent draws provide the n and m values. The two sensor proxies use the same auxiliary indices in separate computations. These common random numbers induce dependence across some rows, never across independent replicates within a row.
- [measure.py](measure.py) uses Gaussian seed sequences [238202, source index, n, block index], in source order census, corrected, raw, with 200 blocks of 5,000. Gaussian means and trusted covariance draws are shared across multipliers for a given source and n. The standalone quantile check uses 238210. Frame and calibration stages are deterministic.
- [Frame log](frame.log) · [Search log](calibration.log) · [Cap verification](cap_checks.log) · [Draw log](draw.log) · [Measurement log](measure.log) · [Audit log](audit.log) · [Figures](figures.log) · [Replay hashes](replay.log) · [Repeated measurements](remeasure.log). [audit.py](audit.py) independently constructs dense frame contributions, checks sample covariances against direct draws, verifies the generalized least-squares formula and reconstructs rates, eligibility and paired errors from counts. The full replay regenerated the 40 blocks and checked their [sufficient-statistic digests](draw_hashes.csv), then repeated the measurement calculations. The [CSV checksums](tables.sha256) cover the resulting tables. Both PDF figures were rendered and visually checked.
- **What failed.** No calibration needed a larger outer radius or failed to produce a smaller inner radius. Three known-covariance and 18 estimated-covariance settings failed trusted eligibility. Among known-covariance settings the sole gated resampling flag was raw sensor n = 500, already ineligible. The estimated gated resampling flags were all 12 sensor settings, also ineligible. Trusted-only resampling had six known and 20 estimated flags. Every precision-pool resampling setting was flagged. Model flags are explicit in the paired CSV. In the estimated Gaussian arm two gated rows were flagged, both raw sensor at n = 500 and 1,000. These diagnostics do not change the eligibility rule.
- **What remains unchecked.** I did not independently review the lower-bound derivation or the cited Stein monotonicity proof, certify numerical rounding, prove the search optimal, validate the frozen prediction or sensor correction out of sample, or test any new frames, groupings, sample sizes, pairing-based methods or alternative tuning. The corrected sensor's partial in-sample fit and the Gaussian approximation for small or skewed groups limit interpretation. All conclusions concern only the prespecified finite pools, targets and cells.
"""
text=head+'\n'+body.replace('CALIBRATION_TABLE','\n'.join(cal))
(ROOT/'REPORT.md').write_text(text)
print('Opening table',len(main)-6,'rows. Calibration',len(cal)-2,'rows. Report words',len(text.split()))

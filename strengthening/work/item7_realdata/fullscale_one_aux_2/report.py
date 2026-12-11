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
names={"cholesterol":("NHANES","Routine assay"),"galaxy":("Galaxies","Model score")}
tr={key(r):r for r in rs if r['method']=='trusted'}
main=['# Exactly capped confidence sets for cholesterol and galaxy labels','',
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
assert len(main)==38
head='\n'.join(main)
cal=['| Auxiliary | d | m/n | SE ratios | G | w | k | √(k/q) | Joint at zero | Compact minimum | At s | Lower ratio |',
     '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
for s,t in DESIGNS:
    p=calibration(s,t)
    g=next(x for x in read('geometry.csv') if x['source']==s and int(x['mult'])==t)
    cal.append(f"| {names[s][1]} | {int(p.d)} | {t} | {float(g['min_ratio']):.4f}–{float(g['max_ratio']):.4f} | {p.G:.6f} | {p.w:.2f} | {p.k:.2f} | {p.inner_ratio:.6f} | {p.joint0:.7f} | {p.compact_min:.7f} | {p.at_s:.4f} | {p.lower_ratio:.6f} |")
body=r"""
The first 16 rows use the fixed frame covariances. The next 16 estimate both covariances in each replicate. Each cell uses 100,000 finite-frame replicates and 1,000,000 Gaussian replicates. Both covariance settings use the same point estimates, and the Gaussian prediction for the second setting includes covariance estimation. The 94.5% trusted-only eligibility threshold is separate from the three-SE diagnostic. A flagged row can still be eligible. Decisions use unrounded numbers.

[All methods with Gaussian results alongside](paired_results.csv) · [Counts and errors](counts.csv) · [Gated rows](gated_results.csv) · [Fixed calibrations](calibration.csv)

FINDINGS

## Frames and sampling design

I verified the hashes in the [data-source list](../DATA_SOURCES.md) before parsing and followed the [earlier protocol](../fullscale_one_aux/REPORT.md) with the two new dimensions. The [frame loader](frame.py) opens the four files as data only, in isolated Python with pickle disabled for NumPy. All reported means describe fixed frames.

**Cholesterol, d = 12.** Using the numeric SAS transport reader adapted from [check_source_survey_2.py](../check_source_survey_2.py), I checked unique SEQN values in P_TCHOL, P_BIOPRO and P_DEMO (12,198, 10,409 and 15,560 records). I joined on SEQN and kept adults aged at least 20 with both LBXTC and LBXSCH observed. The 7,878 records form groups by RIAGENDR code 1 then 2, each split into ages 20–29, 30–39, 40–49, 50–59, 60–69 and 70+. The group counts were 548, 540, 604, 633, 775, 707 and 612, 678, 649, 732, 738, 662. The targets are the group means of reference total cholesterol LBXTC. The sole auxiliary is routine-panel LBXSCH. The assays share laboratory provenance. LBXTC is a recorded reference measurement and may differ from physical truth. The two recorded values have frame correlation 0.99478. They coincide on 14.74% of records.

**Galaxy labels, d = 20.** I retained 5,936 of 16,743 rows with model probability Yhat in [0.1, 0.9]. I sorted scores stably and used numpy.array_split to form 20 groups, the first 16 with 297 members and the remaining four with 296. No tied scores straddled a boundary. Each target is the group mean of the binary human spiral label Y. The sole auxiliary is unthresholded Yhat. Group prevalences ranged from 0.09764 to 0.83446. **The galaxy frame was chosen favourably.** An outside survey examined alternatives before proposing this score range and grouping. They were fixed for this experiment. The results cannot establish how the model would perform on the full file or under other groupings.

| Verified local input | SHA-256 |
|---|---|
| NHANES P_TCHOL.xpt | `759cd9c408b5d1b91f6cfb5d5e67920a301f7478c0e90ce7adf4bbd277a45ac8` |
| NHANES P_BIOPRO.xpt | `f242cb9f9da5787f77d81ffb02822350e01cea4adf072d23bc96eb008182010c` |
| NHANES P_DEMO.xpt | `2e46c6c26bf77cd8989f64011ace12cbf42c0f3e03414eb59acc5328c8f87913` |
| galaxies.npz | `7be1d40a049f524fc51e150281541359a47c5eca80343dfac5b1c457fd7eae99` |

A replicate draws n trusted and independently m auxiliary units uniformly with replacement from the same pool. A unit can recur in either sample. The design deliberately does not exploit the pairing of measurements on a unit. Paired estimation would answer a different question. The paired **method comparison** here refers to applying each method to the same replicate. No survey weights, stratified quotas or finite-population correction enter the design.

For known frame share pⱼ, one draw contributes its observed value divided by pⱼ at group j and zero elsewhere. Take the average over the whole sample. Thus E[X] and E[Y] on the original scale are their respective frame group means, even when some sampled groups are empty. With μ the corresponding vector of means, the per-draw covariance is the diagonal second-moment matrix minus μμᵀ, using divisor N for the full frame. At n = 500 the smallest expected trusted counts are 34.27 and 24.93, respectively. In the lowest-prevalence galaxy groups the expected positive count is only about 2.44.

Let T and F denote trusted and auxiliary per-draw covariances. Write WᵀTW = I and WᵀFW = diag(λ), obtained from the generalized eigenproblem. Multiply each sample mean by √n Wᵀ. For t = m/n these coordinates give trusted covariance I and auxiliary covariance diag(λ/t). The standardized bias vector is √n Wᵀ(μ_aux − μ_trusted) with Euclidean length B_W. This yields 0.213, 0.301, 0.425, 0.673 for cholesterol and 1.061, 1.500, 2.121, 3.354 for galaxies. The [earlier reference figures](../check_source_survey_2.log) used stratified sampling without replacement, which has different variances. Here sampling is with replacement even when m exceeds the frame size.

For transformed centre C and radius R, the set of possible original means θ is defined by ‖√n Wᵀθ − C‖ ≤ R. It is an **ellipsoid on the original scale**. The reported radius ratio is a linear scale factor in the same metric as the trusted reference in that replicate. It is neither a volume ratio nor a Euclidean radius in physical units.

[Groups, means and proxy ranges](frame_groups.csv) · [Bias lengths and SE ranges](geometry.csv) · [Eigenvalues and bias components](coordinates.csv) · [T, F and W](matrices.csv)

## Exactly capped calibrations

The outer squared radius is the same χ²_d(.95) quantile q as the trusted ball. The values of q are 21.02606981748307 at d = 12 and 31.410432844230918 at d = 20. The shrinkage coefficients a are 6.802 and 13.452, respectively. I fixed the four calibrations from frame geometry before drawing samples and recorded [their hashes](locked_design.sha256). Each applies across all four n values for that dataset and sample-size ratio. I added no outer buffer and never tuned to an observed sample or measured coverage.

For transformed estimates X,Y, write D² = ‖Y−X‖². If D² ≤ G, report centre X + w(Y−X) and squared radius k. Otherwise report X + min(1,a/D²)(Y−X) and squared radius q. Each selected k is below q and each G exceeds a. The trusted-only reference always uses X and q.

CALIBRATION_TABLE

Here the SE ratios are √(λᵢ/t). The joint column is P(inner ball reported and target covered) at zero bias. The minimum is the refined conditional minimum over 0 ≤ s ≤ 20, where s = ‖Y−θ‖ in transformed units. The global infimum is .95 in the limit s → ∞ under the reference-sphere argument below. The last column is my two-prior derivation carried over from part 1. It has not been independently reviewed. Entries in this calibration table are deterministic numerical calculations without Monte Carlo error.

[Calibration table](calibration.csv) · [Search candidates](search.csv) · [Conditional quadrature](conditional_quadrature.csv) · [Interval bounds](conditional_envelopes.csv) · [Tail constants](cap_checks.csv)

### Conditional calculation

I condition on Y and rotate so the first axis points along Y−θ. The trusted error has first coordinate z ∼ N(0,1), independent of its squared perpendicular length S ∼ χ²_(d−1). For u = s−z, D² = u²+S. Inner success requires

    0 ≤ S ≤ min(G − u², [k − ((1−w)z + ws)²] / (1−w)²).

Outer success requires S > G−u² and

    z² + S − 2a + (a² + 2asu)/(u² + S) ≤ q.

The second inequality is quadratic in S after clearing the positive denominator. I integrated the conditional chi-square masses over z. At zero bias, s² has the law of ∑rᵢ²Zᵢ², rᵢ² = λᵢ/t, with independent standard normals Zᵢ. I integrated the inner contribution against this distribution to obtain joint success. The null gate distribution uses weights 1+rᵢ².

For positive weights vᵢ the weighted chi-square CDF and density use a positive mixture of βχ²_(d+2j), β = min vᵢ, with mixing-index generating function equal to the product over i of √(β/vᵢ) / √(1−(1−β/vᵢ)z). I checked remaining mass below 2 × 10⁻¹². The galaxy proxy has one very small generalized eigenvalue, 0.00036763 before dividing by t. For a sufficiently separated minimum I condition on its normal coordinate by 48-node Gauss–Hermite quadrature and apply the mixture to the remaining coordinates. This avoids dropping that direction or replacing its variance. I checked the pooled quantiles by a second inversion method and both CDFs used in the lower bound by characteristic-function inversion.

[calibration.py](calibration.py) multiplies the positive root of (d−3) asinh(√(q/a₀)) = √(qa₀) by .999 and rounds down to .001. The roots were 6.80917254 and 13.46621349. I searched 17 gate probabilities from .95055 to .999 and weights .02 to .53 by .01. For each candidate I increased k as necessary to attain .9508 conditional coverage on the grid from 0 to 13 by .06 and .9504 null joint success. I chose the smallest feasible grid value of k, added .012 in squared-radius units and rounded up to .01. This is a finite search without an optimality claim.

For each selected rule, the 384-node and 768-node null joint calculations agree within 10⁻⁹. The conditional profile uses 1,536 Gauss–Legendre nodes on [−8,8] and s steps .025 to 20. I refined the grid minimum by adaptive scalar quadrature on [−9,9]. The 4,096-node check at that location agrees within 10⁻⁶. [verify_cap.py](verify_cap.py) also checks between grid points. In each rectangle of (s,z), I use worst endpoint bounds on the inner squared terms. For the outer fraction I bound the numerator above and use the smallest denominator for a positive upper bound or the largest denominator for a negative one. I bound z² above, require S > G−min u² and integrate only the sure-success region. Ambiguous gate regions and |z| > 8 receive no credit. All s strips covering [0,20] have numerical lower estimates above **.9501**. The calculations use double precision. There is no outward-rounded certificate.

As an independent numerical check I simulated 2,000,000 fresh draws per design at zero bias and another 2,000,000 with Y fixed at the refined conditional minimum. Across the 12 comparisons of null gate frequency, null joint success and conditional coverage, the largest absolute difference from quadrature was 1.36 Monte Carlo SE. The check used seed sequence [238403, design index] in calibration table order, after parameters were fixed. [Calibration check results](calibration_mc.csv) · [Script](calibration_mc.py) · [Log](calibration_mc.log)

### Tail beyond 20

The [item-1 reference argument](../../item1_rule/certificate/TAIL.md) applies conditional on Y with the new d, q and a. I rely on monotonicity of the all-positive-part Stein coverage H(s) above √q under the Hwang–Casella root condition as recorded in the [item-1 audit](../../item1_rule/independent_check.md). I did not independently audit that theorem. Switching branches can cost at most the gate probability.

For h = 1/s the inverse-shrinkage calculation integrates on ‖z‖ ≤ √q against standard normal density. Set B = 1+2hz₁+h²‖z‖² and τ = 2ah²/[B(1+√(1+4ah²/B))]. The density multiplier with Jacobian is

    (1+τ)^d/(1+2τ) × exp[−τ(z₁/h + ‖z‖²) − τ²B/(2h²)].

Its integral is even in h, with constant .95 and quadratic coefficient K = a(d−2−a/2) exp(−q/2) (q/2)^(d/2)/Γ(d/2+1). The expansion follows from τ = ah²−2az₁h³+O(h⁴) and the truncated z₁² integral given by the χ²_(d+2) CDF. K is 2.28769 at d = 12 and 5.76570 at d = 20. On the complex disk |h| ≤ .01, √q < 5.61 yields |B−1| < .116 and |τ| ≤ 32|h|². The absolute exponent is below 2 and the prefactor below 1.08. The multiplier is analytic after removing the singularity at zero and bounded by 16. Cauchy's estimate bounds the remainder by 16(100/s)⁴/[1−(100/s)²] for s > 100. For s ≥ M = 100,000 this is below .161/s². Monotonicity therefore gives H(s) ≥ .95 + 1/max(M,s)² for s ≥ 20. Gate probability is bounded by exp[−(s−√G)²/2] by axial projection. At 20 this is below 2 × 10⁻³⁸ for all four gates, and multiplying by max(M,s)² leaves a decreasing bound. This accounts for the vanishing margin in the tail. It supplies no finite-frame or estimated-covariance guarantee.

### Zero-bias lower bound

My part-1 calculation uses a diffuse Gaussian prior on θ. Compare b = 0 to b ∼ N(0,h diag(1+rᵢ²)). In the diffuse limit, posterior covariance diagonals are v₀ᵢ = 1−1/(1+rᵢ²) and v₁ᵢ = 1−1/[(1+h)(1+rᵢ²)]. Denote the corresponding weighted chi-square CDFs by F₀,F₁ and the ordinary χ²_d CDF by F. For a uniformly honest rule, if squared radius x achieves joint success .95 at zero bias then P₀(R² ≤ x) ≥ .95/F₀(x) by maximal posterior mass at the posterior mean. The common diffuse location separates in the limit from the standardized discrepancy, whose covariance is I or (1+h)I. Likelihood-ratio ordering minimizes the alternative event probability at the central discrepancy ball. The conditional alternative miss probability on the event is at least 1−F₁(x). Thus necessarily

    F(F⁻¹(.95/F₀(x)) / (1+h)) × (1−F₁(x)) ≤ .05.

I solved equality in x for 70 geometrically spaced h values from .01 to 20 and locally refined the best h. The table uses √(x/q). This numerical bound concerns the Gaussian zero-bias joint criterion. It does not constrain the radius in each resample.

REMAINING
"""
findings=r"""## Results in the eligible cells

**With frame covariances known, the gated rule improved paired coverage and reduced mean radius in all 16 cells.** The largest size reductions were at m/n = 20. Each frame has a fixed nonzero bias, so increasing n makes that bias larger in trusted standard errors. The two frames show how differently the gain can change with n.

**Cholesterol.** At m/n = 20, mean radius ratios were 0.73034 ± 0.00019 at n = 500 and 0.73336 ± 0.00021 at n = 5,000. The paired coverage increases were +4.421 ± 0.065 and +4.329 ± 0.065 percentage points. The corresponding Gaussian predictions were +4.552 ± 0.021 and +4.368 ± 0.021 points. The probability of a smaller set that covered the truth went from 95.028 ± 0.069% to 93.792 ± 0.076%. The first estimate is within one SE of 95%. The zero-bias joint design criterion does not guarantee 95% joint success at the measured biases.

At m = n, the mean ratio at n = 5,000 was 0.85810 ± 0.00008. The rule entered the inner branch more often than at m/n = 20 at the same n (96.919 ± 0.055% versus 94.338 ± 0.073%) but used a larger inner radius. The paired coverage gain was +2.478 ± 0.056 points against +2.529 ± 0.018 predicted.

![Cholesterol coverage and relative size for both sample-size ratios](cholesterol.png)

[Cholesterol figure in PDF](cholesterol.pdf)

**Galaxies.** At m/n = 20, the mean radius ratio rose from 0.68749 ± 0.00027 to 0.81308 ± 0.00053 as n rose from 500 to 5,000. The chance of a smaller set went from 92.885 ± 0.081% to 55.556 ± 0.157%. The chance of both a smaller set and coverage fell from 92.721 ± 0.082% to 53.002 ± 0.158%. The covered median retained the inner value in all four cells, while the covered 95th percentile was always the full trusted radius. At n = 5,000 and m = n the joint frequency was 68.887 ± 0.146%, with mean radius ratio 0.81959 ± 0.00036. These results apply to the favourably selected score frame.

The largest known-covariance difference between a resampled paired effect and its Gaussian prediction was at galaxy n = 500, m/n = 20. The observed +5.216 ± 0.070 points exceeded the predicted +4.873 ± 0.022 by 0.343 ± 0.074 point, using independent simulation streams. The trusted-only estimate there was 94.604 ± 0.071%, flagged against 95% but 0.104 point above the eligibility threshold. At n = 5,000 the paired difference was +2.469 ± 0.083 against +2.527 ± 0.026 points. The small-n normal approximation is imperfect even in eligible cells.

![Galaxy coverage and relative size for the selected score groups](galaxy.png)

[Galaxy figure in PDF](galaxy.pdf)

**Estimated covariance.** Only the two cholesterol cells at n = 5,000 were eligible. Their common trusted coverage was 94.706 ± 0.071%, meeting the 94.5% threshold but more than three SE below 95%. With m/n = 20 the paired increase was +4.686 ± 0.067 points versus +4.452 ± 0.021 predicted, and the mean radius ratio was 0.73555 ± 0.00022. At m = n the paired increase was +2.728 ± 0.057 points versus +2.571 ± 0.018 predicted, with mean ratio 0.85861 ± 0.00008. The other 14 estimated-covariance rows are reported as normal approximation inadequate. I draw no conclusions about the gated rule from those rows.

**Precision pooling.** Its zero-bias calibration was sensitive to the actual proxy biases. With known covariance and m/n = 20, cholesterol coverage fell from 92.602 ± 0.083% at n = 500 to 56.592 ± 0.157% at n = 5,000. In the galaxy frame it was 11/100,000 (0.011 ± 0.003%) at n = 500 and 0/100,000 at each larger n, with empirical SE zero. The latter counts do not establish zero probability. The pooled radius in that galaxy design was only 0.14206 times the trusted radius. With m = n the galaxy pooling coverage went from 90.051 ± 0.095% to 8.695 ± 0.089%."""
remaining=r"""## Measurements and diagnostics

**Covariance estimation.** Primary calculations use the full-frame T and F. Secondary calculations use each sample's own unbiased covariance with divisor n−1 or m−1, estimated from sums and diagonal second moments of the contribution vectors. I whiten using the Cholesky factor of the estimated trusted covariance, then diagonalize the transformed estimated auxiliary covariance divided by t. I retain the same four sets of gate, weight, radius and shrinkage parameters. In the Gaussian argument the conditional coverage calculation depends on the trusted law and independence from Y. The proxy covariance determines the ratios used for calibration and pooling. For this radial rule with fixed scalar weights, a change of auxiliary eigenbasis alone is an orthogonal rotation and cancels from coverage and the gate. Estimating the trusted metric changes the distribution and loses the known-covariance guarantee.

**Unavailable estimates.** At n = 500, 1,000, 2,000 and 5,000, the galaxy trusted covariance was singular on 23,637, 1,596, 10 and 0 attempts out of 100,000. The corresponding frequencies were 23.637 ± 0.134%, 1.596 ± 0.040%, 0.010 ± 0.003% and 0 ± 0%. The same trusted draws were used for both multipliers. Neither cholesterol sample covariance was singular and the galaxy auxiliary covariances were nonsingular in these runs. With a singular trusted metric no estimated set was reported. There was no ridge, redraw or fallback. All probabilities use the original number of attempts, with no report counting as no coverage, no smaller set and no joint success. Mean ratios use reported sets, and conditional quantiles use covered sets. The known arm retains every replicate. The revised metric counts were also checked using the direct formula below.

For the binary label, a group with no sampled positive makes its estimated contribution variance zero. I checked this mechanism by inclusion–exclusion over the 20 group-specific success events. If qⱼ is the frame probability of a success in group j, the probability of any group missing a success is the alternating sum of (1−∑qⱼ)ⁿ over nonempty group subsets. It is 23.4562% at n = 500 and 1.6616% at n = 1,000. The other possibility, every observation positive, has probability below 4 × 10⁻²¹⁰ already at n = 500. These deterministic frame probabilities agree with the observed rates within two Monte Carlo SE. See [singularity checks](galaxy_singularity.csv).

I also report coverage conditional on producing a set. At n = 500 the galaxy trusted-only estimated coverage was 59.765 ± 0.155% over all attempts and 78.264 ± 0.149% among reports. By n = 5,000 there were no singular draws but coverage was still only 92.734 ± 0.082%. Conditioning on reports would leave eligibility unchanged. The Gaussian plug-in model predicts 92.759 ± 0.026% and 94.806 ± 0.022% over all attempts at those endpoints. It cannot reproduce the empirical mass on singular binary samples.

**Pooling comparator.** With transformed auxiliary variances vᵢ, the pooled centre in coordinate i is Xᵢ + (Yᵢ−Xᵢ)/(1+vᵢ). The squared radius is the .95 quantile of ∑[vᵢ/(1+vᵢ)]Zᵢ², calibrated at zero bias. For known covariance I used the gamma-mixture calculation above. For estimated covariance I recomputed the quantile at each replicate's estimated variances. The implementation in [pool.py](pool.py) and [quantile.cpp](quantile.cpp) divides weights by their maximum and inverts the survival integral on the ray z = .165 + (1+i)u, u ≥ 0. For normalized weights aᵢ, it integrates the imaginary part of exp(−xz)∏(1−2aᵢz)^(−1/2) dz/(πz). This deforms the upper half of the vertical inversion contour within the first quadrant. Gauss–Legendre quadrature and a safeguarded Newton iteration find x, followed by restoring the scale. An alternate contour and finer mesh, equal-weight chi-squares of ranks 1 through d, and 100 independently generated comparison vectors per dimension were checked. The largest absolute difference from the gamma expansion on the latter tests was below 2 × 10⁻¹¹. Selected actual replicates were also checked with the finer mesh. See [quantile tests](quantile.log).

**Gaussian prediction.** In true generalized coordinates the two sample-mean errors are independent N(0,I) and N(√n Wᵀ(μ_aux−μ_trusted), diag(λ/t)). The estimated arm uses the same mean draws and independent Bartlett factors for the exact Gaussian sample covariance distributions at n−1 and m−1 degrees of freedom. I re-estimated coordinates in that model as in the resampling arm. For known covariance the trusted Gaussian reference is .95. For estimated covariance it is the F distribution CDF with d and n−d degrees of freedom at q(n−d)/[d(n−1)]. The maximum absolute simulation discrepancy was 1.36 SE or less. [Trusted reference checks](gaussian_trusted_check.csv) include all settings.

[Additional checks](gaussian_gate_pool_check.csv) use characteristic-function inversion for known-covariance gate entry and pooling coverage at the actual bias vector. These are CDFs of squared independent Gaussian norms. They agree with the model estimates to within 0.00068 in probability. The integral is numerical and is not a reliable measure of extremely small tail probabilities. In a separate calculation, [crosscheck.py](crosscheck.py) replaced the generalized eigenvectors by a direct inverse of the diagonal-minus-rank-one trusted covariance. All trusted and gated hit counts, inner counts, joint counts, gained and lost hits matched in all 32 resampling settings.

**Monte Carlo errors.** For any proportion p̂ from N attempts I report √[p̂(1−p̂)/N]. The diagnostic flag is p̂ + 3 SE < .95. Eligibility is p̂_trusted ≥ .945 within each resampled covariance setting. All methods see common observations within a replicate. For u gained hits and v lost hits, the paired difference is Δ = (u−v)/N with SE √[(u+v−NΔ²)/(N(N−1))]. Differences between resampling and independent Gaussian predictions use the root sum of squared SEs. The long and paired CSVs include coverage and flag, strict size reduction, joint success, gated inner frequency, mean radius ratio, both conditional quantiles, and associated counts and errors. The inner frequency equals the strict-size frequency for the gated rule. There is no inner branch for the other methods.

The mean-ratio SE is the sample standard deviation divided by the square root of the number reported. Reported medians and 95th percentiles use nearest ranks ⌈pN_covered⌉. Their conditional empirical bootstrap SEs use the order-statistic distribution from beta CDF differences, dropping at most negligible tail mass. A two-point distribution can give a near-zero SE for a stable quantile or a large one close to a jump. For example, in the known-covariance cholesterol cell at n = 2,000, m/n = 20 the covered 95th percentile was 0.71736 ± 0.04630. At n = 5,000 it was 1.00000 ± 0.00000. If there are no covered draws, conditional quantiles are blank. All errors refer to simulation variability on fixed frames without multiplicity adjustments.

## Reproduction and checks

Run `bash run.sh --replay` from this directory for a full reconstruction and replay, or `bash run.sh` for a single reconstruction with hash checks. The [runner](run.sh) uses Python 3.10.12 at `python -I -B`, NumPy 2.2.6, SciPy 1.15.3 and two locally compiled C++17 helpers. It enforces CPU-only computation, nice 10, single-threaded BLAS and at most four worker processes in a parallel phase. The calibrated inputs are hashed before the first sample. Full reruns need the original four files in their existing relative locations.

- [draw.py](draw.py) generates NumPy default_rng integers with seed sequence [238401, dataset index, block index, stream]. Cholesterol is 0, galaxies 1. The 20 blocks contain 5,000 replicates each. Stream 0 is trusted and 1 auxiliary. [accumulate.cpp](accumulate.cpp) sums contributions and their squares at the specified prefixes. The use of prefixes creates dependence across cells while keeping replicates independent within a cell.
- [measure.py](measure.py) uses Gaussian sequences [238402, dataset index, n, block index] for 200 blocks of 5,000 replicates. The same Gaussian mean innovations and trusted covariance draws are shared across multipliers for a given frame and n. All indices start at zero. The quantile test seed is 238410.
- [Frame log](frame.log) · [Calibration log](calibration.log) · [Cap checks](cap_checks.log) · [Draw log](draw.log) · [Measurement log](measure.log) · [Audit](audit.log) · [Direct metric and model checks](crosscheck.log) · [Figures](figures.log). [audit.py](audit.py) checks dense frame moments, sample covariances from regenerated indices, CDFs at the lower-bound roots, interval continuity, decision counts, flags and paired errors. Both PDF figures were rendered and visually inspected.
- [Resampling replay](replay.log) matched all 40 [block digests](draw_hashes.csv). REPLAY_RESULT [CSV hashes](tables.sha256) and the full count files are retained. Temporary sufficient statistics are removed after [delivery checks](delivery.log). The previous experiment's folder was read only. The first replay shell stopped after all 40 sample blocks matched and before the second measurement pass began. I restarted that pass from the verified blocks.

## Failures and limits

- All four designs attained a smaller inner radius with the exact outer cap. None of the 16 known-covariance settings failed trusted eligibility. Four trusted estimates were flagged, the galaxy rows at n = 500 and 1,000 for both multipliers. None of the known-covariance gated estimates was flagged. Thirteen of the 16 known-covariance pooled estimates were flagged.
- Estimated covariance failed the eligibility criterion in 14 of 16 settings. Every estimated trusted and pooled resampling estimate was flagged. The three gated resampling flags were galaxy n = 500 at both multipliers and n = 1,000 at m = n. All three were ineligible. No claim about the gated procedure is made in any ineligible row. The Gaussian flags appear separately in the paired results.
- I did not certify floating-point rounding, prove search optimality, independently audit the lower-bound derivation or Stein monotonicity, or test other frames, sampling designs, groupings, model fits, label noise or reference assay errors. I did not validate the survey weights or infer national cholesterol levels. No claim extends beyond these two frozen frames and the reported design. The shared laboratory provenance, proxy-based selection of the galaxy frame and loss of a reliable estimated metric in sparse binary samples all matter for interpretation."""
replayed=all((ROOT/f).is_file() for f in ['replay.log','remeasure.log']) and 'PASS 16 cells' in (ROOT/'remeasure.log').read_text() and (ROOT/'replay.log').read_text().count(': OK')==len((ROOT/'tables.sha256').read_text().splitlines())
status=('[Repetition of all measurements](remeasure.log) reproduced the result tables byte for byte.' if replayed else 'The measurement replay is recorded separately when the optional replay is run.')
body=body.replace('FINDINGS',findings).replace('CALIBRATION_TABLE','\n'.join(cal)).replace('REMAINING',remaining).replace('REPLAY_RESULT',status)
text=head+'\n'+body
(ROOT/'REPORT.md').write_text(text)
print('Opening table',len(main)-6,'rows. Calibration',len(cal)-2,'rows. Words',len(text.split()),'repeated measurements verified',replayed)

# Finite-sample certificates for the single specified shell

**Proved here, using the finite experiment in supplement lines 1689–1759.** Throughout this note the Gram is whitened with the lower Cholesky factor of the two-difference covariance. The scaled noise rows have covariance identity divided by L. All widths in the tables are squared. The two lower bounds use valid priors in (lb:finite). The two upper bounds use explicit procedures with coverage on the entire unbounded union.

## Explicit procedures

**Proved here, with the manuscript's free-maximum certificate.** Take the two full-Gram slices at dimension ratio 1 and enlarged cutoff u. At each H choose the affine weights minimizing worst squared loss on their union, as in supplement lines 723–745 and 772–778. Use the fixed squared radius U = u m − (u−1)s at those weights, with m=2.153209613 and s=191/2235. For an empty union, choose any center and the same radius. Indeed, for any Gram S feasible in an enlarged slice, S' = (S+(u−1)Γ)/u is in the corresponding unit slice by convexity, since Γ has zero cost. If both faces are present their transformed diagnostics remain common. For any mixture, concavity of g gives g(mix S) ≤ u g(mix S')−(u−1)g(Γ). For two active faces the manuscript's certified free maximum bounds g(mix S') by m (supplement, lines 1272–1299 and 1329–1352). For a single face the valid pair GLS bound is at most max(s_i)q_1(1)<m. Thus U is an everywhere valid loss bound on the union.

**Proved here.** One biased column suffices to rotate its mean onto one row in the latent Gram decomposition. Taking the realized central rows as feasible in the profile bounds the true joint cost by
$$
   P=(\operatorname{tr}W/L-3-\log\det(W/L))/2+V/(2L),
   \quad W\sim W_3(I,L-1),\quad V\sim\chi^2_2,
$$
independently, uniformly in the true length and label. This is the rank-one version of the pivot in supplement lines 759–768. With k=3 and ν=L−1, choose u to be any value of (L+log M(t))/(tL), where 0<t<(ν−k+1)/L and
$$
 \log M(t)=\tfrac12tLk[\log(L/2)-1]
 -[\tfrac12(\nu-tL)k+1]\log(1-t)
 +\log\Gamma_k((\nu-tL)/2)-\log\Gamma_k(\nu/2).
$$
Integration of the Wishart and chi-square densities gives this exact moment. We minimize the expression in one dimension to tighten the cap. Regardless of optimizer accuracy, evaluation at a feasible t suffices. When the true slice contains the actual Gram, the ball covers. Markov's inequality bounds the probability of the complement by exp(−L).

**Proved here.** The second procedure tests whether to use the known-valid-pair GLS ball on the nominal face i, returning the whole space on rejection. Let K be the whitened competing gradient at the moving saddle minus 1e−10 times the identity. Check its signed noncentral term directly. For any symmetric tilt A with eigenvalues k_m<1/2, put η_m=k_m/(1−2k_m) and let a_m be the components of the (whitened) mean direction in the eigenbasis of A. Write M_A(b) for the exact log-MGF divided by L and ν_m=Lb a_m²/(1−2k_m). Under that tilt, X=L tr(AH) is a sum of independent η_m χ²_L(ν_m). Its variance is V=2 Σ(L+2ν_m)η_m². A bound for its density supremum, also capping the exponential tail prefactor at one, is
$$
 F_A(b)=\min\left(1,\frac{\exp(32/L)}{\sqrt{2\pi V}}+
 \frac{e^{-8}\Gamma(L/8-1/2)}
 {4\sqrt{\pi}\max_m|\eta_m|\Gamma(L/8)}\right).
$$
Indeed, invert the absolute characteristic function. At frequencies satisfying 1+4 max|η_m|² ξ² ≤ exp(64/L), log(1+x)≥x/(1+x) and the exact noncentral exponent bound it by exp(−V ξ² exp(−64/L)/2). Outside this interval use one central chi-square factor (1+4 max|η_m|² ξ²)^(−L/4), split its exponent in half, and integrate the remaining Student integral. Integrating the tilted tail against exp(−x) gives P(tr(AH)≥h) ≤ F_A(b) exp(L[M_A(b)−h]).

**Proved here.** The algorithm picks a split x in [0,b*], with b* the competing length at the moving saddle. For b≥x the coefficient of b in M_K is strictly negative and F_K(b) decreases. Thus the threshold h_1=M_K(x)+1+log F_K(x)/L ensures competing acceptance probability ≤exp(−L). For b≤x the threshold h_2=[max(M_{tK}(0),M_{tK}(x))+1+log F_{tK}(0)/L]/t is valid for any feasible t>1. Use h=max(h_1,h_2) and choose x,t by scalar minimizations. Accept the nominal label when tr(KH)≥h. Nominal rejection is bounded using the same inequality with A=−w K, the known nominal b=B, and threshold −w h. If its log probability plus L is r<0, use nominal GLS tail probability exp(−L)(1−exp(r)) for the pair ball. The nominal joint failure is bounded by the sum, every other length on the same face has coverage by the ordinary pair bound, and a competing miss requires false acceptance. Keep the smaller cap from the two explicit procedures.

## Finite priors

**Proved here.** A singleton nominal prior already forces squared radius s times the (1−exp(−L))-quantile of χ²_L divided by L. One can reveal the full bias vector to the decision maker. The independent centered all-study location noise still has covariance sI/L, and its Gaussian ball probability is largest at zero offset.

**Proved here.** For the stronger integral, put probability 1/2 at the nominal sphere and 1/2 at the minimizing competing sphere of the moving saddle. For each H, posterior target centers in the difference plane are separated by distance D. A putative finite report of radius R has projected discrepancy at least D/2 in the direction of their difference in one state. Conditional posterior variance along any one direction in that state is at most
$$
 V_j=s/L+\alpha_j^2b_j\,2/(L-1+\sqrt{(L-1)^2+4\kappa_j^2}),
 \qquad \kappa_j=L\sqrt{b_j a_j^\top H a_j}.
$$
To verify this, let m be the spherical posterior axial mean at concentration κ. Its covariance eigenvalues are m' along the tilt and m/κ off axis. The power series for ψ gives m/κ as a weighted mean of 1/(L+2n) under weights proportional to (κ²/4)^n/[n!(L/2)_n], hence m/κ decreases and m'≤m/κ. The spherical integration-by-parts equation is m'=1−m²−(L−1)m/κ. Together with m'≥0 it gives
$$
 \frac{2\kappa}{L+\sqrt{L^2+4\kappa^2}}
 \le m \le
 \frac{2\kappa}{L-1+\sqrt{(L-1)^2+4\kappa^2}}.
$$
The vector centers in this distance calculation are −α_j√b_j m times the unit direction Za_j/||Za_j||.

**Proved here.** Set e=s χ²_{L−1,.01}/L. Conditional on the latent direction, the Gaussian location noise perpendicular to the projected separation vector has covariance sI_{L−1}/L, hence the probability of squared perpendicular error below e is ≤.01 for any offset by Gaussian unimodality. For R²≥e the conditional probability of failure in the poorly aligned state is at least
$$
 c(R,H)=\left[\frac{g^2}{g^2+\max_j V_j}-.01\right]_+,
 \qquad g=[D/2-\sqrt{R^2-e}]_+,
$$
by the one-sided variance bound along the separation vector and a union bound. For a whole-space or over-cap report the nominal state fails with probability one. Thus one half times the integral of c(R,H) against the pointwise lesser of the two orbit Gram densities is a lower bound on the Bayes failure in (lb:finite). This bypasses its conditional maximization over centers while preserving the required direction of inequality.

## Computing a lower sum

**Proved here.** Use coordinates (H11,H12,H22) centered at the saddle. The normal column has (N−N_alt)-gradient pairing 1/L and the other columns are tangent, whitened by the tangent Hessian of (N+w N_alt)/(1+w) and scaled by 1/√L. In these coordinates divide [−10,10]×[−4,4]² into rectangular cells. Drop the complement and unsafe cells, since all contributions are nonnegative. The CSV files retain the width obtained by setting the lower failure sum to 1.00001 times exp(−L). Zero in the two-orbit column means that sum alone did not improve the recorded endpoint. This is a lower sum with analytic inequalities on the entire cells, so omitted tails and finite mesh size can weaken the bound only.

**Proved here.** The code evaluates a lower density at each cell using the exact Wishart normalizing constant and the following bounds. At its center H0 let E_r be the three half-edges and define h=Σ ||H0^(−1/2) E_r H0^(−1/2)||_F. Discard h≥1 and nonpositive H0. Then det H≤det(H0)(1+h)^2. For z=aᵀHa use its exact affine extrema z_lo,z_hi on the cell and half-range δz. In the radial formula an upper bound for N is its center value plus the sum of absolute first-order half-edge increments, plus
$$
   h^2/[4(1-h)^2]+b^2(\delta z)^2/[q(1+q)^2],
   \qquad q=\sqrt{1+4b z_{\rm lo}}.
$$
This follows from the central log-determinant Hessian and differentiating the angular term. For the finite spherical prefactor write the angular integral as exp(L A(η)) times the integral of exp(L[F(t)−F(t0)])(1−t²)^(−3/2) times the exact sphere normalization, with F(t)=ηt+(log(1−t²))/2 and t0 its maximizer. Set σ=(1−t0²)/√(L(1+t0²)). Partition (t−t0)/σ in [−4,4] into half-unit intervals. Each contribution uses the minimum amplitude and minimum σ, and the maximum of σ²L(1+t²)/(1−t²)² over all intermediate t between t0 and the subinterval. Gaussian integration then gives a finite lower bound, uniformly over the cell's entire axial tilt range. The code bounds D from below using the exact affine extrema of a_jᵀHa_k, interval cosines and the two bounds on m above. It bounds V_j from above. Multiplying these lower values by the exact volume and summing gives the result. All probabilities of order exp(−L) are evaluated relative to exp(−L) or in logarithms.

**Computed in floating point.** The main sweep used L=d in {80,320,1280,5120,20480,81920,327680}, with ten z values from −1 to 6 plus an additional run at 8. Files finite.csv and finite_z8.csv use 96 normal cells and 48×48 tangent cells. finite_fine.csv refines z=1.4,1.5 at L=20480,327680 to 240×120×120. Each grid is a valid separate lower sum. These are useful finite bounds with possible substantial distance to the exact optimum. They do not estimate that distance by a mesh error.

**Computed in floating point.** The numerical output uses IEEE binary64 and guarded positive branches. Use five-place outward rounding, with an additional 0.00001 of width slack at each endpoint for printed tables. The lower integral is inverted 0.001% above the failure budget; classifier acceptance is used with at least 1e−6 of log-budget slack. Independent 50-decimal checks, representative cell corners, and the root residuals are in finite_check.txt. Numerical roundoff is checked empirically and is not interval-certified. The feasible pivot and classifier multipliers give the upper bound even if their one-dimensional optimizations stop short of the minimum.

**Computed in floating point.** Across the spot checks at L=80,1280,327680, the largest high-precision log-tail error was 1.34e−10. The largest stationarity/cost residual was below 1e−14. At the sampled cell centers and corners the independent 50-decimal restricted angular-integral density exceeded the cell lower bound in every case, by at least 0.02028 in log density. The finite-sample parameter uses the target rate 1−(z+0.5 log L)/L, solved separately for each shell.

## Selected numerical brackets

**Computed in floating point.** The following endpoints include the additional outward slack described above. Each cell is a lower and upper bound on the sharp squared width at that finite L; the range reflects the strength of the chosen priors and procedures. Independent single- and three-orbit constructions in the main report sharpen some lower endpoints.

| L=d | z | Label 1 | Label 2 |
|---:|---:|---:|---:|
| 80 | -1 | [0.37399, 0.52316] | [0.37399, 0.72957] |
| 80 | 1.2 | [0.37399, 2.64577] | [0.37399, 2.64577] |
| 80 | 1.3 | [0.37399, 2.64577] | [0.37399, 2.64577] |
| 80 | 1.5 | [0.37399, 2.64577] | [0.37399, 2.64577] |
| 80 | 2 | [1.41086, 2.64577] | [1.49063, 2.64577] |
| 80 | 3 | [1.52912, 2.64577] | [1.61607, 2.64577] |
| 80 | 8 | [1.48558, 2.64577] | [1.57025, 2.64577] |
| 1280 | -1 | [0.38407, 0.53715] | [0.38407, 0.74908] |
| 1280 | 1.2 | [0.38407, 0.53773] | [0.38407, 0.74989] |
| 1280 | 1.3 | [0.38407, 2.20014] | [0.38407, 2.20014] |
| 1280 | 1.5 | [0.38407, 2.20014] | [0.38407, 2.20014] |
| 1280 | 2 | [1.68747, 2.20014] | [1.78202, 2.20014] |
| 1280 | 3 | [1.70932, 2.20014] | [1.80519, 2.20014] |
| 1280 | 8 | [1.71635, 2.20014] | [1.81267, 2.20014] |
| 20480 | -1 | [0.38492, 0.53834] | [0.38492, 0.75075] |
| 20480 | 1.2 | [0.38492, 0.53837] | [0.38492, 0.75079] |
| 20480 | 1.3 | [0.38492, 2.15726] | [0.38492, 2.15726] |
| 20480 | 1.4 | [0.38492, 2.15726] | [0.38492, 2.15726] |
| 20480 | 1.5 | [1.71816, 2.15726] | [1.81408, 2.15726] |
| 20480 | 2 | [1.73135, 2.15726] | [1.82809, 2.15726] |
| 20480 | 3 | [1.73659, 2.15726] | [1.83365, 2.15726] |
| 20480 | 8 | [1.73946, 2.15726] | [1.83670, 2.15726] |
| 327680 | -1 | [0.38499, 0.53844] | [0.38499, 0.75088] |
| 327680 | 1.2 | [0.38499, 0.53844] | [0.38499, 0.75088] |
| 327680 | 1.3 | [0.38499, 2.15355] | [0.38499, 2.15355] |
| 327680 | 1.4 | [1.72281, 2.15355] | [1.81896, 2.15355] |
| 327680 | 1.5 | [1.73760, 2.15355] | [1.83461, 2.15355] |
| 327680 | 2 | [1.74066, 2.15355] | [1.83785, 2.15355] |
| 327680 | 3 | [1.74196, 2.15355] | [1.83923, 2.15355] |
| 327680 | 8 | [1.74274, 2.15355] | [1.84006, 2.15355] |

## Reproduction

`finite.py` produces `finite.csv` (main sweep, L=d in {80,320,1280,5120,20480,81920,327680}, ten z values from −1 to 6), `finite_z8.csv` (z=8) and `finite_fine.csv` (refined grid at z=1.4,1.5); see `python finite.py --help` for the options `--levels`, `--z`, `--steps`, `--out`. `verify_finite.py` prints the independent 50-decimal spot checks recorded in `finite_check.txt`. Both import nothing outside this folder; run them inside it with `PYTHONDONTWRITEBYTECODE=1` and `OPENBLAS_NUM_THREADS=1`. The manuscript sources consulted were its main text, supplement and the companion programs `label_bias_frontier.py`, `label_contact_geometry.py`, `verify_label_bias.py` and `check_multisource_frontier.py` (read only).

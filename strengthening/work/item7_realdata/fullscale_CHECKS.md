# Full-scale one-auxiliary experiment: independent check (10 Dec 2026)

Report: `fullscale_one_aux/REPORT.md`, read in full; both figures inspected.

## Recomputed independently (`check_fullscale.py`, `check_fullscale.log`; separate resampling code, known covariance, m = 20n)
Percentages; report (100,000 resamples) / independent check (40,000, or 10,000 at n = 5,000; error about .11, or .22).

| Cell | Trusted | Gated rule | Smaller ball and covered |
|---|---|---|---|
| census, n = 500 | 94.96 / 94.85 | 99.28 / 99.27 | 94.52 / 94.31 |
| census, n = 5,000 | 95.06 / 94.93 | 98.52 / 98.50 | 87.26 / 86.99 |
| corrected sensor, n = 1,000 | 94.72 / 94.66 | 98.00 / 97.97 | 74.50 / 74.28 |
| corrected sensor, n = 2,000 | 95.00 / 94.81 | 96.67 / 96.53 | 49.16 / 49.30 |
| corrected sensor, n = 5,000 | 94.93 / 94.73 | 95.46 / 95.65 | 3.78 / 3.94 |
| raw sensor, n = 1,000 | 94.72 / 94.67 | 94.83 / 94.86 | 0 / 0 |

Capped rule in the Gaussian model, coverage given the auxiliary at distance s from the truth (2,000,000 draws, error
.015 points): smallest value found 95.12% at s = 4.46 (census calibration; report 95.110) and 95.08% at s = 4.82
(raw calibration; report 95.104); 95.1% at s = 40. Inner-to-trusted radius ratios .73649 / .73834 / .76165 as reported.

Not rechecked: m = n cells, the estimated-covariance arm, the Gaussian predictions, the tail argument for large s
(it leans on the item-1 monotonicity argument, applied here at d = 10), the lower-bound column, the pooling numbers.

## What it shows (covariances known, the theorems' setting)
1. **Gain on real data.** Census prediction (bias .5–1.5 trusted standard errors): the rule reports a ball of radius
   .736 of trusted and covers, in 94.5% (n = 500) to 87.3% (n = 5,000) of resamples; its coverage is 98.5–99.3%
   against 95.0% for the trusted ball. With an auxiliary sample no larger than the trusted one (m = n) the inner
   radius is .855 and the small ball is reported and covers in 92.7–94.8%.
2. **Graceful decline.** Corrected sensor (bias 2.2 / 3.1 / 4.9): small ball and covered in 74% / 49% / 4%;
   coverage 98.0 / 96.7 / 95.5%.
3. **Protection.** Raw sensor (bias 18–58): the small ball never appears in 100,000 resamples; coverage equals the
   trusted ball's within Monte Carlo error.
4. **Agreement with the Gaussian model.** In the 17 eligible cells the resampling numbers sit on the Gaussian
   predictions (largest gap in the paired coverage difference: .49 point, corrected sensor, n = 1,000).
5. Precision pooling: coverage 74% falling to 0 on the census data.
6. The rule is exactly capped (outer radius = trusted radius) at d = 10 for all five calibrations.

## Limits
- **Estimated covariances.** The trusted-only chi-square ball itself under-covers when the covariance is estimated
  (census 91.8–94.7%, sensors 80.6–93.6%), so 18 of 20 cells are ineligible and nothing is concluded there. This is a
  problem of the plug-in normal approximation with sparse groups, common to every method; a practical version needs
  a radius that accounts for the estimated covariance. In the two eligible cells (census, n = 5,000) the gated rule
  covers 98.7% and 97.2%.
- Honesty of the capped d = 10 rules in the Gaussian model is numerical (quadrature, rectangle bounds in floating
  point, a tail argument); no outward-rounded certificate.
- Two finite pools, one grouping, chosen n and m. Both pools carry the two measurements on the same units and the
  experiment does not use that pairing; the sensor correction was partly fitted on the same release.

# Second run (cholesterol d = 12, galaxy labels d = 20): independent check (10 Dec 2026)

Report: `fullscale_one_aux_2/REPORT.md`; results table, findings, calibration table, failure and limits sections
read; galaxy figure inspected.

## Recomputed independently (`check_fullscale2.py`, `check_fullscale2.log`; separate resampling code, known covariance, m = 20n)
Percentages; report (100,000 resamples) / independent check (40,000, or 10,000 at n = 5,000).

| Cell | Bias B_W | Trusted | Gated rule | Smaller ball and covered |
|---|---|---|---|---|
| cholesterol, n = 1,000 | .301 / .301 | 95.06 / 95.10 | 99.54 / 99.49 | 94.96 / 94.86 |
| cholesterol, n = 5,000 | .673 / .673 | 95.02 / 94.65 | 99.35 / 99.26 | 93.79 / 93.67 |
| galaxy, n = 500 | 1.061 / 1.061 | 94.60 / 94.45 | 99.82 / 99.81 | 92.72 / 92.59 |
| galaxy, n = 2,000 | 2.121 / 2.121 | 94.82 / 94.92 | 99.17 / 99.21 | 82.27 / 82.34 |
| galaxy, n = 5,000 | 3.354 / 3.354 | 94.96 / 94.91 | 97.43 / 97.51 | 53.00 / 52.24 |

Capped rules in the Gaussian model (1,000,000 draws, error .02 points): smallest conditional coverage found 95.08%
(d = 12, s = 4.54; report 95.116) and 95.13% (d = 20, s = 4.87; report 95.105); 95.2% and 95.4% at s = 40.

Note: galaxy n = 500 is eligible in the report (trusted 94.60 ± .07) and just below the threshold in the smaller
independent run (94.45 ± .11). The two are consistent; the cell is borderline and should be described so.

Not rechecked: m = n cells, estimated-covariance arm, Gaussian predictions, tail argument, lower-bound column.

## What it adds
Inner-to-trusted radius ratio of the exactly capped rule, m = 20n: .736 and .738 (d = 10), .717 (d = 12),
.664 (d = 20); at m = n: .855, .869, .854, .746. The gain grows with the dimension, as the theory says.
- Cholesterol (bias .2–.7): small ball and covered in 95.0–93.8% of resamples at every n; rule coverage 99.3–99.5%.
- Galaxy (bias 1.1–3.4): 92.7% → 53.0% as n grows; rule coverage 99.8% → 97.4%.
- All 16 known-covariance cells eligible; resampling on the Gaussian prediction (largest gap .34 point).
- Estimated covariance: eligible only for cholesterol at n = 5,000 (rule coverage 99.4% and 97.4%); with binary
  labels the galaxy trusted covariance is singular in 23.6% of samples at n = 500.
- Caveats: the galaxy frame (score range, grouping) was chosen favourably by the data-source survey that proposed it; the two
  cholesterol assays share laboratory provenance and the reference value is a recorded measurement.

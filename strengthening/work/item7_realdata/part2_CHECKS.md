# Part 2 (two auxiliaries on the vaccine data): independent check (10 Dec 2026)

Report: `part2_two_aux/REPORT.md`, read in full.

## Recomputed independently from `prepared/vaccine_waves.csv` (closed forms, no simulation)
| Quantity | Report | Independent check |
|---|---|---|
| standard-error ratios, A and B | .05739–.10298, .14588–.21111 | identical |
| trusted radius (95.25% cutoff, d = 8) | 3.9574 | 3.9574 |
| screen's radius when it keeps B | 1.0072 | 1.0072 |
| bias lengths against the central benchmark, A and B | 21.3106, 13.5532 | identical |
| trusted centre's distance to the central benchmark | 4.3259 | 4.3259 |
| semi-synthetic coverage at λ = 0 / .05 / .10 (d = 8) | 99.701% / 80.157% / 2.093% | 99.75% / 80.06% / 2.07% for the trusted + B pair ball alone (noncentral chi-square), consistent |

Not rechecked: the 250,000-draw coverage grid, the hull's numbers, the 99% repeat, the rounding sensitivity.

## What it shows
1. Inside the model ("one of the two auxiliaries is exactly unbiased") all rules pass the simulated coverage gate
   at the real configuration.
2. On the real data the screened union (and the hybrid, which has no proof of honesty) keeps B, rejects A and
   reports a ball of about a quarter of the trusted radius **that contains the benchmark under none of the five
   scenarios**. The manuscript's rule falls back to the trusted study at this dimension (radius 1.37 times trusted).
3. The reason is not a defect of the screen. B is 5 to 7 times more precise than the trusted panel, so the pooled
   ball has radius about one trusted standard error in total, and a residual bias of B of .7 trusted standard errors
   in total (5% of its estimated bias) already takes coverage from 99.7% to 80%; 1.4 (10%) takes it to 2%.
   With both auxiliaries biased alike, coverage is zero.
4. Consequence for the paper: with a precise auxiliary, the assumption "one label is exactly reliable" carries the
   whole guarantee and cannot be checked from the data; the two-auxiliary rules should not be shown on this dataset
   as a success. It is a sharp illustration of why the tolerance version (result 4) matters, and it argues for
   stating the two-auxiliary results with an explicit tolerance.

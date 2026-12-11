# Part 1 (one auxiliary on the vaccine data): independent check (10 Dec 2026)

Report: `part1_one_aux/REPORT.md`, read in full.

## Recomputed independently (`check_part1.py`, `check_part1.log`; separate code, 400,000 draws per cell, full samples only)
| Quantity | Report | Independent check |
|---|---|---|
| observed discrepancy D and gate, A (d = 11) | 20.1802 vs 4.5286 | identical |
| observed discrepancy D and gate, B (d = 8) | 10.6755 vs 4.1337 | identical |
| outer weight, A and B | .01463, .03094 | identical |
| inner radius / trusted radius, A and B | .73400, .79171 | identical |
| outer radius / trusted radius, A and B | 1.00885, 1.01010 | identical |
| zero bias, P(inner ball and covered), A and B | .96005, .96426 (quadrature) | .95971, .96466 (Monte Carlo, se .0003) |
| coverage at bias 4.75 in the observed direction (the report's worst cell), A and B | .95397, .95507 | .95469, .95524 (se .0003) |

Not rechecked: the early samples, the conditional quadrature and interval bounds, the two-prior lower bound
(.678, .703), the comparators, the semi-synthetic grid, the 99% repeat.

## What it shows
1. The certified one-auxiliary construction carries over to unequal standard errors without adding noise: the report
   conditions on the auxiliary estimate, so one calculation covers every bias. Numerical evidence only (quadrature
   plus a 300,000-draw screen); no outward-rounded certificate.
2. Potential gain at this configuration: radius .734 (A) and .792 (B) of the trusted radius with probability about
   .96 when the bias is zero; the lower bound for any honest rule is .678 and .703.
3. On the real data there is no gain, and that is the correct behaviour: the two surveys sit 20 and 11 trusted
   standard errors from the trusted panel, far outside the gate (4.5 and 4.1), so the rule reports the outer ball.
   Pooling, test-then-pool, the tolerance rule and both mixtures have simulated coverage between 0 and 52% somewhere
   on the bias grid.
4. Semi-synthetic: with 10% of the estimated bias retained (2.3 and 1.4 trusted standard errors) the smaller ball
   is reported 77% (A) and 91% (B) of the time and coverage stays above 95%.

## Points to keep in view
- The rule built here is **not** capped at the trusted radius: its outer ball is 0.9–1.3% larger. The report calibrates
  the outer branch at 95.5% to leave room for the simulation gate. The item-1 rule is exactly capped; a capped
  version at unequal standard errors has not been built.
- The pass rule fixed in advance for this part ("lower confidence limit of the smallest cell at least 95%") rejects a
  rule whose coverage is exactly 95%, so the usual trusted ball "failed" it. That is a flaw of the gate, not of the
  trusted ball. A sound gate allows Monte Carlo error below the level, or exempts rules with exact coverage.
- Every comparison of a ball with the administrative benchmark can flip under the rounding of the published
  estimates; no coverage statement is drawn from the real data.

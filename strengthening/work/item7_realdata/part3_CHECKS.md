# Part 3 (tolerance curve on the vaccine configuration): independent check (10 Dec 2026)

Report: `part3_tolerance/REPORT.md`, read in full.

## Recomputed independently (`check_part3.py`, `check_part3.log`; separate code, 1,000,000 draws per cell)
| Quantity | Report | Independent check |
|---|---|---|
| trusted radius, B (d = 8) and A (d = 11) | 3.937933, 4.435667 | identical |
| zero-tolerance radius ratio, B and A | .771474, .718365 | identical (from the printed parameters) |
| lower-bound ratio at zero, B and A | .696068, .676708 | identical (closed form) |
| zero-tolerance rule: P(small ball and covered) at bias 0 | .9525 (target) | .95228, .95214 |
| the same at bias .265 (the reported jump) | .95 | .95024, .94993 |
| rule recalibrated for tolerance 3: ratio; P(small and covered) at bias 3; smallest coverage seen | .889 / .837; .9525; .9523 / .9520 | .9528 / .9523; .9524 / .9524 near bias 6 |
| rule recalibrated for tolerance 10: P(small and covered) at bias 10 | .9525 | .9522 / .9524 |

Not rechecked: the search that minimises the inner radius (no optimality claim in the report either), the
interpolation and tail arguments for coverage between grid points, the positive-tolerance lower bounds, the
restricted-weight comparison.

## What it shows
The guaranteed radius (the radius that is reported, with coverage, with probability at least 95% for every bias of
length at most the tolerance) as a function of the tolerance, in trusted standard errors of the whole vector:

| Tolerance | 0 | 3 | 10 | 20 |
|---|---|---|---|---|
| B (d = 8) | .771 | .889 | .984 | .999 |
| A (d = 11) | .718 | .837 | .970 | .995 |

So a worthwhile guarantee needs the bias to be within a few trusted standard errors; beyond about 10 the gain is
under 3%. The vaccine surveys sit at 13.6 (B) and 22.7 (A): reading .993 and .997.

## Points to keep in view
- The jump of the fixed rule at .265 is set by the slack chosen in the calibration (joint probability .9525 at
  zero against a requirement of .95), not by the problem. Part 1's rule, calibrated with joint probability .96 at
  zero, keeps its small ball further. Only the recalibrated curve is a result.
- The crossing points 22.15 and 30.47 are gains of a few parts per million and depend on allowing pooling weights
  near zero; with the original weight grid the curve stops improving at 5.0 and 6.9. Not a finding to quote.
- Parts 1 and 3 built the rule independently with different conventions (part 1: no added noise, more slack;
  part 3: noise added to equalise the auxiliary's standard errors, less slack). Zero-bias ratios .792 / .734 against
  .771 / .718: the same picture.
- Outer ball .45–.51% larger than trusted (not capped), as in part 1.
- Finite-sample numerical illustration; it is not derived from statements A1–A4, which are asymptotic.

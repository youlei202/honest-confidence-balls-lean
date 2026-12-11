# Independent line-by-line review

| File | Content |
|---|---|
| `AUDIT.md` | Verdict for each proof step of `../derivation/REPORT.md`: steps 2, 4 and 6 correct; step 1, the constants and the main statement correct after a stated fix; steps 3 and 5 have gaps. Separate answers on the transfer from confidence balls to the test (step 5), the test in the exact experiment (step 3), attainable widths (step 4), the critical cluster set (step 6), the role of `d/L`, and the exact upper test of `../independent_derivation.md`. A comparison of the two derivations; independent recomputations (Section 4); the five lemmas still to be written (Section 5). |
| `recompute_mixed_heights.py` | Closed mixed heights `M_i` and revealed heights `F_i` at contact: 85-digit mpmath Newton/KKT solve with a convex-duality check, and a conic program in CVXPY with Clarabel (results: `AUDIT.md` Section 4.1). |
| `recompute_exact_test.py` | Nominal rejection probability divided by `delta` for the exact conditional test of the second derivation at `z = z_c`, `d = L = 50, 100, 200`, by two quadratures at 30–38 digits; uses 4 worker processes (results: `AUDIT.md` Section 4.2). |

Both scripts are independent of the code of the two derivations, read no files, and can be run from any directory with
numpy, scipy and mpmath, plus cvxpy with Clarabel for `recompute_mixed_heights.py`. No output logs are stored; the
results are the tables in `AUDIT.md`. The scripts were not rerun after the review.

# Independent checks of the constants, the mixed heights and the exact test

These scripts were written from the formulas of the supplement and the definitions of `../derivation/REPORT.md`, without
reading the code of either derivation or of the review. All values are floating-point evaluations, not
interval-certified.

| Script | Output | What it checks |
|---|---|---|
| `check_window_constants.py` | `check_window_constants.log` | (A) contact data `B*`, `H*`, `t` per label; (B) the constants `A, Q, h, k, r, lambda, U, V, d_0, d_1, a, b'`, `C*`, `z_c` and `beta_i` at 40 digits; (C) the claimed leading prefactor of the diagnostic-Gram density against the exact density at `d = L = 10^3 ... 10^6`; (D) the two Gaussian integrals of the local test by direct numerical integration. |
| `check_mixed_height.py` | `check_mixed_height.log` | Closed mixed heights `M_i` at contact, from the supplement's lift formulas and the contact data of `check_window_constants.py` (imported from this folder), with a strictly feasible point as a one-sided check that does not depend on the optimiser. |
| `check_exact_test.py` | `check_exact_test.log` | Monte Carlo (fixed seed; 200,000 draws in each of 8 settings) of the claim behind the exact upper test of `../independent_derivation.md`: on the competing face `L T` given `W` is noncentral chi-square, so acceptance equals the nominal level for every bias vector. |

Run with numpy, scipy and mpmath and `PYTHONDONTWRITEBYTECODE=1`, from any directory. The scripts read no files and
write to stdout; the logs are their stored output. `check_mixed_height.py` takes a few seconds, and rerun it reproduces
its log exactly. `check_exact_test.py` takes more than a minute. The `RuntimeWarning` at the top of two logs comes from
the double-precision starting search in `contact()`, which can try a point with non-positive determinant. The contact
is then refined by Newton's method at 40 digits.

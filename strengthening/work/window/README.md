# Result 6: a sharp threshold inside the contact window

**Status: not a finished theorem.** Two independent derivations, by different routes, agree on the statement and on
both constants. The second derivation was shown the conjectured two-value shape but not the constant. The constants
have been evaluated independently a third time. An independent line-by-line review
of the proof accepts its architecture, finds gaps in two of the six proof steps (steps 3 and 5), and lists five lemmas
that still have to be written, including the transfer from confidence balls to the test. The 210 finite-sample
brackets in `derivation/` have been checked by nobody but their author; the limit statement does not use them.

## Statement (as restricted)

Worked design of the manuscript (`eq:ms-example`): `Gamma = [[1, 1/20, 0], [1/20, 1/8, 1/40], [0, 1/40, 1/5]]`,
`tau = 1`, labels `i = 1, 2`, `f = 3 - i`. Assume

- `v = d/L -> 1`;
- the squared bias length `B_n` tends to the label's contact `B_i*(1)`;
- `z_n = L[1 - rho_{v,i}(B_n)] - (1/2) log L -> z` finite, where
  `rho_{v,i}(B) = min_H max{N_{v,i}(H,B), J_{v,f}(H)}` is evaluated at the **exact** `v = d/L`;
- the squared cap `u` is fixed, strictly between the revealed height `F_i` and the closed mixed height `M_i`.

Claim: `e^L` times the minimax joint failure at cap `u` tends to `C* e^z`, with

    C* = 0.273602155112102897...,    z_c = -log C* = 1.296080216393042933...,

the same for both labels. Hence the sharp squared width `W_{i,n}(B_n)` tends to `F_i` if `z < z_c` and to `M_i` if
`z > z_c`. At `z = z_c` every value in `[F_i, M_i]` is a limit along some sequence, so `z_n -> z_c` alone determines no
height. The window holds one sharp threshold and no intermediate height.

| Label | `B_i*` | `F_i` | `M_i` | `beta_i = 1/(2 rho')` | `c_i = z_c / rho'` |
|---|---:|---:|---:|---:|---:|
| 1 | 9.918426618331 | 0.53574261 | 1.95154879 | 4.80498530419 | 12.45529278564 |
| 2 | 8.471989403158 | 0.74450162 | 2.02182178 | 4.10425828066 | 10.63889592107 |

At `d = L` the critical boundary sits at `B_i* - (beta_i log L + c_i)/L + o(1/L)`. The manuscript's table gives the
left limits as 1.95153 and 2.02179. Three independent computations put them at 1.95155 and 2.02182, so the table is
low in the fifth decimal; this does not touch the threshold. Notation: `derivation/REPORT.md` (Sections 1 and 3) and
`independent_derivation.md` (Appendix A). The second derivation writes `K`, `z_*` and `V_i` for `C*`, `z_c` and
`M_i`.

## Evidence

| File | Content |
|---|---|
| `derivation/REPORT.md` | First derivation: finite criterion (Section 1), finite-sample brackets (Section 2), the limit and its constants (Section 3), proof in six steps (Section 4), checks (Section 5). Annexes and scripts are in the same folder, see `derivation/README.md`. |
| `independent_derivation.md` | Second derivation, made independently of the first and by a different route: two scalar statistics of the whitened differences, an exact conditional upper test, and an interval enclosure of `z_c`. The confidence-ball transfer and the global localization are given as proof sketches. The model and the known theory are in its Appendix A. |
| `comparison.md` | Comparison of the two derivations, the independent checks of the constants, a summary of the review, and the standing of the result. |
| `review/AUDIT.md` | Independent line-by-line review of the first derivation's proof, with the second derivation alongside: a verdict per step, answers on the transfer (step 5) and on the role of `d/L`, its own recomputations, and the five lemmas still to be written. |
| `checks/` | Independent evaluation of the constants and of the density prefactor, of the closed mixed heights, and a Monte Carlo check of the exact upper test. See `checks/README.md`. |

## How far it has been checked

| Item | Status |
|---|---|
| `C*`, `z_c`, contact data, least-favourable variances | Both derivations agree. An independent evaluation (`checks/`, 40 digits) matches the first derivation to every digit it prints (15) and the second to 18 digits. The review reproduces `C*` and `z_c` to 60 digits. The second derivation's 70-digit interval enclosure of `z_c` was not re-run: its code is not in this repository. |
| Leading constant of the diagnostic-Gram density | Checked against the exact density at `d = L = 10^3 ... 10^6`: relative error `0.93/L`. |
| Local minimax testing problem (proof step 2) | Checked by hand and by numerical integration. The point-competitor value (`z = 1.2960810992`) differs from `z_c` in the seventh digit, and both derivations use the mixture constant. |
| Exact upper test of the second derivation | Its distributional claim was checked by Monte Carlo (`checks/check_exact_test.log`) and followed by hand. The ratios at `z_c` for `L = 50, 100, 200` were reproduced by the review to 10 digits. The rows at `z = 0` and `z = 2` were not. |
| Closed mixed heights `M_i` | Three independent computations agree: 1.9515488 and 2.0218218. The review used 85 digits plus a conic program. These are floating-point values, not interval-certified. |
| Proof (first derivation) | Line-by-line review. Correct: steps 2, 4 and 6. Correct after a stated fix: step 1, the constants and the main statement. **Gap:** steps 3 and 5. |
| Proof sketches (second derivation) | The transfer sketch treats bounded centres only, so it is incomplete. The nominal asymptotic of the exact test is a sketch. |
| 210 finite-sample brackets (`derivation/brackets.csv`) and their certificates | **Checked by nobody but their author.** The review read their formulas, not the rows. Rerunning the author's own code reproduces the stored files: `collect_brackets.py` gives `brackets.csv`, `verify_finite.py` gives `finite_check.txt`, and the certificate replay `mixed_upper.py --check-only` gives `mixed_upper.csv` and `mixed_upper_large.csv`. That shows the files are consistent; it is not an independent check of the certificates. |

## Known gaps

1. Five lemmas still to be written, in this order (`review/AUDIT.md`, Section 5):
   1. the moving-saddle local expansion, with `z_n` defined through the exact `v = d/L`;
   2. a global upper test, closing the prefactor bound for competing lengths near zero, or adopting the second derivation's exact conditional test;
   3. uniform conditional concentration of the full Gram on fixed local boxes;
   4. the fixed-box, finite-orbit transfer from confidence balls to the test;
   5. finite-sample continuity and the critical cluster set along general `v_n -> 1`.
2. `derivation/REPORT.md` never displays the definition of `z_n` (the one above, with the exact `d/L`). With the rate at
   `v = 1` instead, a bounded `d - L = k` moves `z` by `+0.0321 k`.
3. The 210 finite-sample brackets are unreviewed. They agree with the limit only at very large `L`: `L ~ 3e5` below
   the threshold, `L = 1e10 ... 1e12` just above it. Convergence is slow, so the statement is asymptotic and is not a
   finite-sample guide.
4. Open in both derivations: the width on the equality path `z_n = z_c` at every index, the rate of convergence, and
   degenerate contacts, for example a competing minimising length of zero.
5. The second derivation's computation archive (interval certificate and finite-`L` checks) is not part of this
   repository, and its Section 7 references have not been checked against their primary sources.

## How to run

Requirements: Python 3 with numpy, scipy and mpmath. Two scripts need more:

- `derivation/mixed_upper.py` also needs sympy and cvxpy with the Clarabel solver. cvxpy is imported even for
  `--check-only`.
- `review/recompute_mixed_heights.py` also needs cvxpy with Clarabel.

Use `PYTHONDONTWRITEBYTECODE=1` and `OPENBLAS_NUM_THREADS=1`.

| Folder | Where to run | Scripts |
|---|---|---|
| `derivation/` | **Inside the folder.** `finite.py` is imported by `mixed_upper.py`, `revealed_lower.py`, `revealed_two.py`, `revealed_upper.py` and `verify_finite.py`, and the replay commands read their JSON files by relative path. | Seconds each: `check_constants.py` prints `C*`, `z_c`, `M_i` at 38 and 70 digits; `verify_finite.py` reproduces `finite_check.txt`; `collect_brackets.py` rewrites `brackets.csv` in its own folder; `mixed_upper.py --check-only mixed_upper_certificates.json` replays certificates. The sweeps (`finite.py`, `three_state.py`, `revealed_lower.py`, `revealed_two.py`, `revealed_upper.py`, `mixed_upper.py` without `--check-only`) were not timed here and include high-precision runs at `L` up to `10^12`. Their commands are in `REPORT.md` Section 5 and in the annexes. |
| `checks/` | Any directory. The scripts read no files, and `check_mixed_height.py` imports `check_window_constants.py` from its own folder. | `check_mixed_height.py` (seconds), `check_window_constants.py`, `check_exact_test.py` (Monte Carlo with a fixed seed, more than a minute). Each writes to stdout; the stored output is the `.log` next to each script. |
| `review/` | Any directory. The scripts read no files. | `recompute_mixed_heights.py`, `recompute_exact_test.py` (4 worker processes). No logs are stored; the results are tables in `review/AUDIT.md`, Section 4. |

# First derivation of the window threshold

Status: see `../README.md`. The labels "Proved here", "Checked here" and "Computed" in these files are the author's own.
An independent line-by-line review (`../review/AUDIT.md`) finds gaps in proof steps 3 and 5 and lists five lemmas still
to be written. The finite-sample brackets in this folder have been checked by nobody but their author.

| File | Content | Produced by |
|---|---|---|
| `REPORT.md` | Finite criterion (Section 1), finite-sample brackets (Section 2), limit and constants (Section 3), proof (Section 4), checks and reproduction commands (Section 5) | — |
| `upper.md` | Local densities, local minimax test, uniform test in the exact experiment, attainable widths (proof steps 1–4 in detail) | — |
| `finite.md` | Finite-sample certificates on one shell: explicit procedures, two-orbit priors, lower sums | `finite.py` → `finite.csv`, `finite_z8.csv`, `finite_fine.csv`; `verify_finite.py` → `finite_check.txt` |
| `revealed_lower.md` | Single-orbit and two-point lower bounds on the revealed side, the limiting revealed height, a finite affine rule | `revealed_lower.py` → `revealed_lower.csv`; `revealed_two.py` → `revealed_two.csv`; `revealed_upper.py` → `revealed_upper.csv`, `revealed_upper_large.csv` |
| `mixed_upper.md` | Finite upper certificates on the ambiguous branch | `mixed_upper.py` → `mixed_upper.csv`, `mixed_upper_large.csv`, `mixed_upper_130.csv`, `mixed_upper_certificates.json`, `mixed_upper_large_certificates.json` |
| `three_state.md` | Three-orbit lower bounds close to the mixed height | `three_state.py` (CSV on stdout) → `three_state.csv`, `three_state_fine.csv`, `three_state_edge.csv`, `three_state_130.csv` |
| `brackets.csv` | The 210 finite-sample brackets (label, `L = d`, `z`, lower, upper, and the source file of each endpoint) | `collect_brackets.py` (from the CSV files above) |
| `check_constants.py` | Contact, `C*`, `z_c`, `beta_i`, least-favourable variances and `M_i`, at 38 and 70 digits with two tangent charts (prints; no log stored) | — |

Run every script **inside this folder** with numpy, scipy and mpmath (`mixed_upper.py` also needs sympy and cvxpy with
Clarabel), `PYTHONDONTWRITEBYTECODE=1` and `OPENBLAS_NUM_THREADS=1`. The options of each script are listed by `--help`;
the commands for the main runs are in `REPORT.md` Section 5, `finite.md` and `mixed_upper.md`.

Reproducibility: these runs each take seconds and reproduce their stored results exactly:

- `check_constants.py`: the printed constants;
- `verify_finite.py`: `finite_check.txt`;
- `collect_brackets.py`: `brackets.csv`;
- `mixed_upper.py --check-only mixed_upper_certificates.json`: `mixed_upper.csv`;
- `mixed_upper.py --check-only mixed_upper_large_certificates.json`: `mixed_upper_large.csv`.

They re-execute the author's own code. They show that the stored files are consistent; they are not an independent
check of the bracket certificates.

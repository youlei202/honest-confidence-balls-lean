# Correction to two table entries (left limits of the closed mixed height)

## Result

The "Left limit" entries of the label table in the main text read 1.95153 (label 1) and 2.02179 (label 2); the
"Either" row repeats 1.95153, and the supplement says "about 1.95153". The values to five decimals are
**1.95155 and 2.02182**.

## Evidence

Three independent floating-point computations, one at 85 digits, agree:

| Source | Label 1 | Label 2 |
|---|---|---|
| manuscript table | 1.95153 | 2.02179 |
| computation 1 (window report, folder `work/window/` on branch `strengthening/window-threshold`) | 1.95154879 | 2.02182178 |
| computation 2 (85-digit recomputation in the independent review of that report, same folder) | 1.951548793956 | 2.021821782901 |
| computation 3 (`check_mixed_height.py`, this folder) | 1.9515487940 | 2.0218217829 |

The height is a maximum, so one feasible point above the table's value settles the direction:
`check_mixed_height.log` shows, for each label, a strictly feasible point (costs .999999978661 and .999999985879,
both below 1; floating-point evaluations) with values 1.9515487792 and 2.0218217711. The same script reproduces the
manuscript's witness values 1.80142861 and 1.90179181 as a check of conventions.

A Lean proof (branch `strengthening/lean-results`) shows the two values lie strictly inside (1.951545, 1.951555)
and (2.021815, 2.021825). They therefore round to 1.95155 and 2.02182, and the printed entries 1.95153 and
2.02179 lie outside these intervals.

## Limits

- The three computations above are floating-point evaluations, not interval-certified; the certified statement
  is the Lean enclosure on the other branch.
- The caption calls these entries numerical evaluations, not certified bounds; the differences are 2e-5 and 3e-5
  and no other statement depends on them. Whether any other statement of the manuscript uses these two entries was
  checked by reading only, not exhaustively.
- The manuscript source is not in this repository, so this folder only records the finding.

## Files and how to run

- `check_mixed_height.py`: computation 3 (optimiser value and a strictly feasible point for each label); output in
  `check_mixed_height.log`. The first two lines of the log are a NumPy warning (logarithm of a non-positive
  determinant at a trial point of the double-precision start search in `contact()`).
- `check_window_constants.py`: contact data (B*, H*) used by `check_mixed_height.py`, written from the supplement's
  formulas; it also contains checks of the window constants that are not needed here.
- The two scripts are copies of the corresponding checks in `work/window/` on the window-threshold branch; only
  comments may differ.

Run from this folder, with numpy, scipy and mpmath (`check_window_constants.py` is imported):

    PYTHONDONTWRITEBYTECODE=1 python -B check_mixed_height.py   # compare with check_mixed_height.log

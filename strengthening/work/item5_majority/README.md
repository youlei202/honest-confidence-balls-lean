# Result 5: majority closed form

## Result

`item5_majority.tex` / `.pdf` (draft text for the manuscript, not part of `main.tex` or `supplement.tex`): for
K auxiliary studies that are independent of each other and of the trusted study and equally precise (Γ = I), with
allowed faces "at least q of the K auxiliaries are reliable" and a nominal face naming exactly q reliable
auxiliaries,

    D_J(1) = 1/√(1 + (2q − K)₊)   in every target dimension d ≥ 1,

so there is no first-order gain unless a strict majority of the auxiliaries is promised reliable. The note gives a
complete proof (upper bound through the smallest enclosing ball and Carathéodory's theorem; attainment by an explicit
configuration), the asymptotic radius under the condition of the manuscript's Theorem 6, a scope remark, two further
remarks (balls as simultaneous intervals for contrasts; an engineering analogue, as motivation only) and three
classical references the manuscript lacks.

## Evidence and checks

- The proof was written out and checked by hand.
- Numerical maximisation of the enclosing radius over configurations agrees with the formula:
  target dimension 1, six pairs (K, q), in the second half of `../../check_hull.py` (the first half of that script
  simulates the exact-pivot hull ball of result 2; no log of the dimension-1 run is kept on this branch); target dimension 2, K = 3,
  q = 1, 2, 3 (radii 1.0000, 0.7071, 0.5000), in `../../check_majority_dim2.py` with `../../check_majority_dim2.log`.

## Limits

- This written proof is not machine-checked.
- Only independent studies of equal precision are covered. Equal marginal precision with correlated studies,
  unequal precisions, and nominal faces that promise more studies reliable are outside the proof.
- Of the three references, only Hwang and Casella (1982) was read; what the other two prove has not been checked
  against the papers. Two further candidate items and a 2012 review are listed as unread. All should be read before
  they are cited.

## How to run

From the `strengthening` folder, with NumPy and SciPy:

    PYTHONDONTWRITEBYTECODE=1 python -B check_majority_dim2.py   # compare with check_majority_dim2.log
    PYTHONDONTWRITEBYTECODE=1 python -B check_hull.py            # first half: hull-ball simulation (result 2); second half: dimension 1

To rebuild the PDF, run `pdflatex` twice on `item5_majority.tex`.

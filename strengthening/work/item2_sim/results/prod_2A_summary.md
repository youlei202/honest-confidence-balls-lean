# Study 2A, production run: summary

Run: 612 settings (95% and 99%; d = 20, 40, 80; nominal label 1 or 2; 51 bias values c from 0 to 4.5, the bias
c*sqrt(L) placed in the first coordinate of the auxiliary study that does *not* carry the nominal label), n = 1, the
worked covariance, 20,000 draws per setting, the same draws for every method. About 5 h 50 min wall time on 24
processes; 499,386 worker-seconds; no error or traceback in the log. Per-setting JSON output `prod_2A/` (not included
here), log `prod_2A.log`. Scripts (read the JSON output only): `../summarize_2A.py`, `../analyze_2A.py`; spot check on
fresh draws `../spot_2A.py`.

Methods. `proposed`: the manuscript's two-auxiliary rule as its suite simulates it. `joint_only`: the same without
the label step. `screened_union`, `exact_pivot_hull`, `hybrid`: the three two-auxiliary comparators
(`../README.md`, "Two auxiliaries"). `revealed_gls`: the exact ball from the two studies known to be unbiased (the
label given; an oracle). `revealed_pair_matched`: the same pair with the manuscript's level and tail bound.
Radius ratio: square root of the 1 - delta quantile of the squared radius among covered draws, over the trusted one.

## What the run shows

1. **Coverage.** No method is below its level beyond sampling noise. The two methods with exact level (trusted,
   revealed exact pair ball) average .94991 and .95008 at 95% and .98999 and .98998 at 99%; 8, 3, 5 and 7 of their
   306 cells have a 95% upper limit below the level (7.65 expected). Smallest coverage of the others: manuscript's
   rule .9970 / .9993, hybrid .9937 / .9985, screened union .9943 / .9985, hull .9938 / .9990 (95% / 99%).
2. **The manuscript's two-auxiliary rule does give a smaller ball**, unlike its one-auxiliary rule (Study 1A): its
   covered-quantile radius is below the trusted one in all 612 cells, and the probability of a ball that is covered
   and strictly smaller is at least .9915. It is conservative (coverage .997 or more at 95%).
3. **The hybrid is smaller than the manuscript's rule in every one of the 612 cells**, by the covered-quantile radius
   and by the median radius: ratio hybrid / manuscript between .42 and .97. At zero bias and 95% the ratio to the
   trusted radius is .465 / .413 / .378 (d = 20 / 40 / 80) against .765 / .638 / .545; at the largest bias, label 1,
   .401 / .387 / .375 against .431 / .407 / .390, where the oracle has .346. The largest value on the bias grid is
   .64 / .53 / .46 against .94 / .76 / .62.
4. Why the hybrid needs both parts: the hull alone never comes down to the identified level (.879 / .683 / .543 at
   the largest bias, 95%, label 1) and is larger than the trusted ball in 5 cells (99%, d = 20, large bias; up to
   1.073); the screened union alone is never larger than the trusted ball, but before identification it is larger
   than the manuscript's rule at d = 40 and 80 (.648 against .638, .636 against .545 at zero bias). Separately,
   `joint_only` (not a part of the hybrid) is larger than the trusted ball in 45 cells (all at d = 20; up to 1.103).
5. **The reference rows reproduce.** d = 40, in units n r^2 / L: hybrid 3.180, 5.125, 1.975 on label 1 and 3.194,
   5.233, 2.754 on label 2 (95% c = 0; 95% c = 2.73; 99% c = 3.35); the manuscript's rule 7.585, 10.430, 2.173 and
   7.603, 10.691, 3.030. The reference values of the independent check script `../../../check_hybrid.py` (3.202,
   5.156, 1.975; 3.201, 5.323, 2.754) used a different summary (a missed draw counted as infinite) and a factor
   1.002; on 200,000 fresh draws the suite's rule gives 3.195, 5.155, 1.975 and 3.196, 5.292, 2.754 under that
   summary and 3.191, 5.120, 1.975 and 3.192, 5.251, 2.754 under the production one. Agreement with the reference
   values is within 0.6%; the largest gap is at label 2, c = 2.73 (5.292 against 5.323; the analysis that introduced
   the three rules reported 5.28).

## Limits

- A simulation, not a proof: the written proof of honesty for the hull, the union and the hybrid is still to be
  produced. One bias direction, one covariance (known), n = 1.
- 20,000 draws: standard error .0015 for a coverage near .95 and about .0005 near .995; a smallest-of-51 value is
  biased downward.
- The solver's "solution may be inaccurate" warning is printed 144 times: 22 to 26 per block of 102 settings, that
  is about once per worker and block, so the log gives only a lower bound (at least one affected draw per roughly
  85,000). It
  concerns the manuscript's rule only; the comparators are closed-form.
- The label-selection flags in the output were not analysed (their meaning was not confirmed from the code).

- "Near contact" in the table is a fixed reference bias, the contact length of the limit with d/L = 1 (3.149 and
  2.911). Here d/L is between 4.3 and 26.7, so it is not the identification point of each (d, L).

## Full table

settings found: 612 of 612
| delta | d | label | bias values done | method | smallest coverage (at c; 95% lower limit) | ratio at smallest c | ratio near contact | ratio at largest c | ratio range over the grid |
|---|---|---|---|---|---|---|---|---|---|
| 0.05 | 20 | 1 | 51 (0–4.5) | trusted | 0.9467 (c = 3.2; 0.9435) | 1.000 | 1.000 (c = 3.14935) | 1.000 | 1.000–1.000 |
| 0.05 | 20 | 1 | 51 (0–4.5) | proposed | 0.9984 (c = 2.95; 0.9977) | 0.765 | 0.936 (c = 3.14935) | 0.431 | 0.431–0.941 |
| 0.05 | 20 | 1 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.735 | 0.963 (c = 3.14935) | 1.057 | 0.735–1.057 |
| 0.05 | 20 | 1 | 51 (0–4.5) | screened_union | 0.9948 (c = 2.73; 0.9937) | 0.665 | 0.401 (c = 3.14935) | 0.401 | 0.401–0.837 |
| 0.05 | 20 | 1 | 51 (0–4.5) | exact_pivot_hull | 0.9954 (c = 0.15; 0.9944) | 0.442 | 0.717 (c = 3.14935) | 0.879 | 0.442–0.879 |
| 0.05 | 20 | 1 | 51 (0–4.5) | hybrid | 0.9943 (c = 2.73; 0.9932) | 0.465 | 0.401 (c = 3.14935) | 0.401 | 0.401–0.637 |
| 0.05 | 20 | 1 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.587 | 0.612 (c = 3.14935) | 0.616 | 0.587–0.616 |
| 0.05 | 20 | 1 | 51 (0–4.5) | revealed_pair_matched | 0.9993 (c = 0.15; 0.9989) | 0.431 | 0.431 (c = 3.14935) | 0.431 | 0.431–0.431 |
| 0.05 | 20 | 1 | 51 (0–4.5) | revealed_gls | 0.9459 (c = 3.35; 0.9427) | 0.346 | 0.346 (c = 3.14935) | 0.346 | 0.346–0.346 |
| 0.05 | 20 | 2 | 51 (0–4.5) | trusted | 0.9465 (c = 2.25; 0.9432) | 1.000 | 1.000 (c = 2.91067) | 1.000 | 1.000–1.000 |
| 0.05 | 20 | 2 | 51 (0–4.5) | proposed | 0.9976 (c = 3.6; 0.9968) | 0.765 | 0.941 (c = 2.91067) | 0.509 | 0.509–0.947 |
| 0.05 | 20 | 2 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.735 | 0.978 (c = 2.91067) | 1.103 | 0.735–1.103 |
| 0.05 | 20 | 2 | 51 (0–4.5) | screened_union | 0.9943 (c = 2.91067; 0.9932) | 0.665 | 0.474 (c = 2.91067) | 0.474 | 0.474–0.839 |
| 0.05 | 20 | 2 | 51 (0–4.5) | exact_pivot_hull | 0.9952 (c = 0.9; 0.9941) | 0.442 | 0.728 (c = 2.91067) | 0.940 | 0.442–0.940 |
| 0.05 | 20 | 2 | 51 (0–4.5) | hybrid | 0.9942 (c = 2.91067; 0.9930) | 0.465 | 0.474 (c = 2.91067) | 0.474 | 0.465–0.639 |
| 0.05 | 20 | 2 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.676 | 0.717 (c = 2.91067) | 0.725 | 0.676–0.725 |
| 0.05 | 20 | 2 | 51 (0–4.5) | revealed_pair_matched | 0.9994 (c = 1.65; 0.9990) | 0.509 | 0.509 (c = 2.91067) | 0.509 | 0.509–0.509 |
| 0.05 | 20 | 2 | 51 (0–4.5) | revealed_gls | 0.9470 (c = 3.35; 0.9439) | 0.408 | 0.408 (c = 2.91067) | 0.408 | 0.408–0.408 |
| 0.05 | 40 | 1 | 51 (0–4.5) | trusted | 0.9466 (c = 0.3; 0.9433) | 1.000 | 1.000 (c = 3.14935) | 1.000 | 1.000–1.000 |
| 0.05 | 40 | 1 | 51 (0–4.5) | proposed | 0.9979 (c = 3.1; 0.9972) | 0.638 | 0.755 (c = 3.14935) | 0.407 | 0.407–0.756 |
| 0.05 | 40 | 1 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.620 | 0.766 (c = 3.14935) | 0.835 | 0.620–0.835 |
| 0.05 | 40 | 1 | 51 (0–4.5) | screened_union | 0.9947 (c = 3.1; 0.9936) | 0.648 | 0.766 (c = 3.14935) | 0.387 | 0.387–0.769 |
| 0.05 | 40 | 1 | 51 (0–4.5) | exact_pivot_hull | 0.9966 (c = 0.15; 0.9956) | 0.397 | 0.569 (c = 3.14935) | 0.683 | 0.397–0.683 |
| 0.05 | 40 | 1 | 51 (0–4.5) | hybrid | 0.9940 (c = 2.55; 0.9928) | 0.413 | 0.528 (c = 3.14935) | 0.387 | 0.387–0.531 |
| 0.05 | 40 | 1 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.516 | 0.543 (c = 3.14935) | 0.549 | 0.516–0.549 |
| 0.05 | 40 | 1 | 51 (0–4.5) | revealed_pair_matched | 0.9993 (c = 0.15; 0.9989) | 0.407 | 0.407 (c = 3.14935) | 0.407 | 0.407–0.407 |
| 0.05 | 40 | 1 | 51 (0–4.5) | revealed_gls | 0.9452 (c = 0.6; 0.9419) | 0.346 | 0.346 (c = 3.14935) | 0.346 | 0.346–0.346 |
| 0.05 | 40 | 2 | 51 (0–4.5) | trusted | 0.9455 (c = 1.8; 0.9422) | 1.000 | 1.000 (c = 2.91067) | 1.000 | 1.000–1.000 |
| 0.05 | 40 | 2 | 51 (0–4.5) | proposed | 0.9970 (c = 3; 0.9962) | 0.639 | 0.758 (c = 2.91067) | 0.481 | 0.481–0.759 |
| 0.05 | 40 | 2 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.621 | 0.778 (c = 2.91067) | 0.870 | 0.621–0.870 |
| 0.05 | 40 | 2 | 51 (0–4.5) | screened_union | 0.9944 (c = 2.6; 0.9933) | 0.649 | 0.766 (c = 2.91067) | 0.456 | 0.456–0.769 |
| 0.05 | 40 | 2 | 51 (0–4.5) | exact_pivot_hull | 0.9945 (c = 1.2; 0.9934) | 0.398 | 0.577 (c = 2.91067) | 0.726 | 0.398–0.726 |
| 0.05 | 40 | 2 | 51 (0–4.5) | hybrid | 0.9940 (c = 2.6; 0.9928) | 0.414 | 0.528 (c = 2.91067) | 0.456 | 0.414–0.531 |
| 0.05 | 40 | 2 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.585 | 0.630 (c = 2.91067) | 0.643 | 0.585–0.643 |
| 0.05 | 40 | 2 | 51 (0–4.5) | revealed_pair_matched | 0.9994 (c = 2.6; 0.9990) | 0.481 | 0.481 (c = 2.91067) | 0.481 | 0.481–0.481 |
| 0.05 | 40 | 2 | 51 (0–4.5) | revealed_gls | 0.9464 (c = 0.9; 0.9432) | 0.408 | 0.408 (c = 2.91067) | 0.408 | 0.408–0.408 |
| 0.05 | 80 | 1 | 51 (0–4.5) | trusted | 0.9470 (c = 1.2; 0.9438) | 1.000 | 1.000 (c = 3.14935) | 1.000 | 1.000–1.000 |
| 0.05 | 80 | 1 | 51 (0–4.5) | proposed | 0.9974 (c = 3.75; 0.9966) | 0.545 | 0.621 (c = 3.14935) | 0.390 | 0.390–0.623 |
| 0.05 | 80 | 1 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.533 | 0.622 (c = 3.14935) | 0.672 | 0.533–0.672 |
| 0.05 | 80 | 1 | 51 (0–4.5) | screened_union | 0.9950 (c = 3.15; 0.9940) | 0.636 | 0.717 (c = 3.14935) | 0.375 | 0.375–0.720 |
| 0.05 | 80 | 1 | 51 (0–4.5) | exact_pivot_hull | 0.9967 (c = 2.8; 0.9957) | 0.367 | 0.468 (c = 3.14935) | 0.543 | 0.367–0.543 |
| 0.05 | 80 | 1 | 51 (0–4.5) | hybrid | 0.9945 (c = 3.05; 0.9934) | 0.378 | 0.454 (c = 3.14935) | 0.375 | 0.375–0.457 |
| 0.05 | 80 | 1 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.461 | 0.485 (c = 3.14935) | 0.493 | 0.461–0.493 |
| 0.05 | 80 | 1 | 51 (0–4.5) | revealed_pair_matched | 0.9992 (c = 0; 0.9988) | 0.390 | 0.390 (c = 3.14935) | 0.390 | 0.390–0.390 |
| 0.05 | 80 | 1 | 51 (0–4.5) | revealed_gls | 0.9470 (c = 2.65; 0.9439) | 0.346 | 0.346 (c = 3.14935) | 0.346 | 0.346–0.346 |
| 0.05 | 80 | 2 | 51 (0–4.5) | trusted | 0.9464 (c = 2.75; 0.9432) | 1.000 | 1.000 (c = 2.91067) | 1.000 | 1.000–1.000 |
| 0.05 | 80 | 2 | 51 (0–4.5) | proposed | 0.9970 (c = 4.5; 0.9962) | 0.546 | 0.624 (c = 2.91067) | 0.460 | 0.460–0.626 |
| 0.05 | 80 | 2 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.534 | 0.630 (c = 2.91067) | 0.698 | 0.534–0.698 |
| 0.05 | 80 | 2 | 51 (0–4.5) | screened_union | 0.9946 (c = 2.9; 0.9934) | 0.637 | 0.719 (c = 2.91067) | 0.443 | 0.443–0.721 |
| 0.05 | 80 | 2 | 51 (0–4.5) | exact_pivot_hull | 0.9938 (c = 1.35; 0.9926) | 0.368 | 0.472 (c = 2.91067) | 0.572 | 0.368–0.572 |
| 0.05 | 80 | 2 | 51 (0–4.5) | hybrid | 0.9937 (c = 2.9; 0.9924) | 0.379 | 0.456 (c = 2.91067) | 0.443 | 0.379–0.458 |
| 0.05 | 80 | 2 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0.45; 0.9997) | 0.515 | 0.556 (c = 2.91067) | 0.573 | 0.515–0.573 |
| 0.05 | 80 | 2 | 51 (0–4.5) | revealed_pair_matched | 0.9992 (c = 0.3; 0.9988) | 0.460 | 0.460 (c = 2.91067) | 0.460 | 0.460–0.460 |
| 0.05 | 80 | 2 | 51 (0–4.5) | revealed_gls | 0.9474 (c = 2.3; 0.9442) | 0.408 | 0.408 (c = 2.91067) | 0.408 | 0.408–0.408 |
| 0.01 | 20 | 1 | 51 (0–4.5) | trusted | 0.9886 (c = 4.2; 0.9870) | 1.000 | 1.000 (c = 3.14935) | 1.000 | 1.000–1.000 |
| 0.01 | 20 | 1 | 51 (0–4.5) | proposed | 0.9995 (c = 3.1; 0.9991) | 0.736 | 0.922 (c = 3.14935) | 0.415 | 0.415–0.946 |
| 0.01 | 20 | 1 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.710 | 0.978 (c = 3.14935) | 1.063 | 0.710–1.063 |
| 0.01 | 20 | 1 | 51 (0–4.5) | screened_union | 0.9987 (c = 2.9; 0.9980) | 0.653 | 0.389 (c = 3.14935) | 0.389 | 0.389–0.871 |
| 0.01 | 20 | 1 | 51 (0–4.5) | exact_pivot_hull | 0.9991 (c = 0; 0.9986) | 0.474 | 0.816 (c = 3.14935) | 1.002 | 0.474–1.002 |
| 0.01 | 20 | 1 | 51 (0–4.5) | hybrid | 0.9987 (c = 2.9; 0.9980) | 0.493 | 0.389 (c = 3.14935) | 0.389 | 0.389–0.712 |
| 0.01 | 20 | 1 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.555 | 0.577 (c = 3.14935) | 0.579 | 0.555–0.579 |
| 0.01 | 20 | 1 | 51 (0–4.5) | revealed_pair_matched | 0.9997 (c = 1.35; 0.9993) | 0.415 | 0.415 (c = 3.14935) | 0.415 | 0.415–0.415 |
| 0.01 | 20 | 1 | 51 (0–4.5) | revealed_gls | 0.9889 (c = 2.55; 0.9873) | 0.346 | 0.346 (c = 3.14935) | 0.346 | 0.346–0.346 |
| 0.01 | 20 | 2 | 51 (0–4.5) | trusted | 0.9881 (c = 3.05; 0.9866) | 1.000 | 1.000 (c = 2.91067) | 1.000 | 1.000–1.000 |
| 0.01 | 20 | 2 | 51 (0–4.5) | proposed | 0.9994 (c = 2.55; 0.9990) | 0.735 | 0.935 (c = 2.91067) | 0.490 | 0.490–0.952 |
| 0.01 | 20 | 2 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.709 | 0.995 (c = 2.91067) | 1.102 | 0.709–1.102 |
| 0.01 | 20 | 2 | 51 (0–4.5) | screened_union | 0.9986 (c = 2.9; 0.9979) | 0.651 | 0.459 (c = 2.91067) | 0.459 | 0.459–0.874 |
| 0.01 | 20 | 2 | 51 (0–4.5) | exact_pivot_hull | 0.9992 (c = 0; 0.9988) | 0.472 | 0.827 (c = 2.91067) | 1.073 | 0.472–1.073 |
| 0.01 | 20 | 2 | 51 (0–4.5) | hybrid | 0.9985 (c = 2.9; 0.9979) | 0.491 | 0.459 (c = 2.91067) | 0.459 | 0.459–0.714 |
| 0.01 | 20 | 2 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.642 | 0.678 (c = 2.91067) | 0.683 | 0.642–0.683 |
| 0.01 | 20 | 2 | 51 (0–4.5) | revealed_pair_matched | 0.9998 (c = 1.8; 0.9995) | 0.490 | 0.490 (c = 2.91067) | 0.490 | 0.490–0.490 |
| 0.01 | 20 | 2 | 51 (0–4.5) | revealed_gls | 0.9882 (c = 0.6; 0.9867) | 0.408 | 0.408 (c = 2.91067) | 0.408 | 0.408–0.408 |
| 0.01 | 40 | 1 | 51 (0–4.5) | trusted | 0.9886 (c = 2.73; 0.9870) | 1.000 | 1.000 (c = 3.14935) | 1.000 | 1.000–1.000 |
| 0.01 | 40 | 1 | 51 (0–4.5) | proposed | 0.9993 (c = 3.1; 0.9989) | 0.624 | 0.763 (c = 3.14935) | 0.396 | 0.396–0.768 |
| 0.01 | 40 | 1 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.607 | 0.787 (c = 3.14935) | 0.854 | 0.607–0.854 |
| 0.01 | 40 | 1 | 51 (0–4.5) | screened_union | 0.9986 (c = 2.7; 0.9980) | 0.640 | 0.788 (c = 3.14935) | 0.378 | 0.378–0.796 |
| 0.01 | 40 | 1 | 51 (0–4.5) | exact_pivot_hull | 0.9994 (c = 0; 0.9990) | 0.421 | 0.646 (c = 3.14935) | 0.784 | 0.421–0.784 |
| 0.01 | 40 | 1 | 51 (0–4.5) | hybrid | 0.9986 (c = 2.7; 0.9980) | 0.435 | 0.581 (c = 3.14935) | 0.378 | 0.378–0.588 |
| 0.01 | 40 | 1 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.495 | 0.521 (c = 3.14935) | 0.525 | 0.495–0.525 |
| 0.01 | 40 | 1 | 51 (0–4.5) | revealed_pair_matched | 0.9998 (c = 4.05; 0.9995) | 0.396 | 0.396 (c = 3.14935) | 0.396 | 0.396–0.396 |
| 0.01 | 40 | 1 | 51 (0–4.5) | revealed_gls | 0.9883 (c = 0.15; 0.9868) | 0.346 | 0.346 (c = 3.14935) | 0.346 | 0.346–0.346 |
| 0.01 | 40 | 2 | 51 (0–4.5) | trusted | 0.9888 (c = 1.95; 0.9872) | 1.000 | 1.000 (c = 2.91067) | 1.000 | 1.000–1.000 |
| 0.01 | 40 | 2 | 51 (0–4.5) | proposed | 0.9993 (c = 3.14935; 0.9989) | 0.624 | 0.766 (c = 2.91067) | 0.468 | 0.468–0.772 |
| 0.01 | 40 | 2 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.607 | 0.800 (c = 2.91067) | 0.888 | 0.607–0.888 |
| 0.01 | 40 | 2 | 51 (0–4.5) | screened_union | 0.9985 (c = 2.7; 0.9979) | 0.640 | 0.786 (c = 2.91067) | 0.446 | 0.446–0.796 |
| 0.01 | 40 | 2 | 51 (0–4.5) | exact_pivot_hull | 0.9992 (c = 0.9; 0.9988) | 0.422 | 0.655 (c = 2.91067) | 0.839 | 0.422–0.839 |
| 0.01 | 40 | 2 | 51 (0–4.5) | hybrid | 0.9985 (c = 2.7; 0.9979) | 0.435 | 0.579 (c = 2.91067) | 0.446 | 0.435–0.589 |
| 0.01 | 40 | 2 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.565 | 0.608 (c = 2.91067) | 0.617 | 0.565–0.617 |
| 0.01 | 40 | 2 | 51 (0–4.5) | revealed_pair_matched | 0.9999 (c = 0.9; 0.9996) | 0.468 | 0.468 (c = 2.91067) | 0.468 | 0.468–0.468 |
| 0.01 | 40 | 2 | 51 (0–4.5) | revealed_gls | 0.9882 (c = 3.15; 0.9867) | 0.408 | 0.408 (c = 2.91067) | 0.408 | 0.408–0.408 |
| 0.01 | 80 | 1 | 51 (0–4.5) | trusted | 0.9886 (c = 2.35; 0.9870) | 1.000 | 1.000 (c = 3.14935) | 1.000 | 1.000–1.000 |
| 0.01 | 80 | 1 | 51 (0–4.5) | proposed | 0.9993 (c = 2.65; 0.9988) | 0.538 | 0.634 (c = 3.14935) | 0.383 | 0.383–0.636 |
| 0.01 | 80 | 1 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.526 | 0.641 (c = 3.14935) | 0.693 | 0.526–0.693 |
| 0.01 | 80 | 1 | 51 (0–4.5) | screened_union | 0.9987 (c = 2.7; 0.9981) | 0.630 | 0.738 (c = 3.14935) | 0.369 | 0.369–0.739 |
| 0.01 | 80 | 1 | 51 (0–4.5) | exact_pivot_hull | 0.9997 (c = 1.95; 0.9993) | 0.384 | 0.522 (c = 3.14935) | 0.618 | 0.384–0.618 |
| 0.01 | 80 | 1 | 51 (0–4.5) | hybrid | 0.9987 (c = 2.7; 0.9981) | 0.393 | 0.496 (c = 3.14935) | 0.369 | 0.369–0.498 |
| 0.01 | 80 | 1 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.448 | 0.474 (c = 3.14935) | 0.480 | 0.448–0.480 |
| 0.01 | 80 | 1 | 51 (0–4.5) | revealed_pair_matched | 0.9998 (c = 2.7; 0.9994) | 0.383 | 0.383 (c = 3.14935) | 0.383 | 0.383–0.383 |
| 0.01 | 80 | 1 | 51 (0–4.5) | revealed_gls | 0.9881 (c = 3.2; 0.9866) | 0.346 | 0.346 (c = 3.14935) | 0.346 | 0.346–0.346 |
| 0.01 | 80 | 2 | 51 (0–4.5) | trusted | 0.9879 (c = 3.75; 0.9863) | 1.000 | 1.000 (c = 2.91067) | 1.000 | 1.000–1.000 |
| 0.01 | 80 | 2 | 51 (0–4.5) | proposed | 0.9993 (c = 2.8; 0.9988) | 0.538 | 0.637 (c = 2.91067) | 0.452 | 0.452–0.637 |
| 0.01 | 80 | 2 | 51 (0–4.5) | joint_only | 1.0000 (c = 0; 0.9998) | 0.527 | 0.651 (c = 2.91067) | 0.719 | 0.527–0.719 |
| 0.01 | 80 | 2 | 51 (0–4.5) | screened_union | 0.9986 (c = 2.85; 0.9979) | 0.630 | 0.740 (c = 2.91067) | 0.436 | 0.436–0.740 |
| 0.01 | 80 | 2 | 51 (0–4.5) | exact_pivot_hull | 0.9990 (c = 1.05; 0.9985) | 0.384 | 0.529 (c = 2.91067) | 0.656 | 0.384–0.656 |
| 0.01 | 80 | 2 | 51 (0–4.5) | hybrid | 0.9986 (c = 2.85; 0.9979) | 0.393 | 0.498 (c = 2.91067) | 0.436 | 0.393–0.498 |
| 0.01 | 80 | 2 | 51 (0–4.5) | revealed_face_only | 1.0000 (c = 0; 0.9998) | 0.503 | 0.547 (c = 2.91067) | 0.561 | 0.503–0.561 |
| 0.01 | 80 | 2 | 51 (0–4.5) | revealed_pair_matched | 0.9998 (c = 2.65; 0.9995) | 0.452 | 0.452 (c = 2.91067) | 0.452 | 0.452–0.452 |
| 0.01 | 80 | 2 | 51 (0–4.5) | revealed_gls | 0.9886 (c = 2.4; 0.9870) | 0.408 | 0.408 (c = 2.91067) | 0.408 | 0.408–0.408 |

## Cross-cutting checks (output of analyze_2A.py)

```
1. coverage by level
  delta=0.05 trusted                cells=306 min=0.9455 at (d,label,c)=(40, 2, 1.8) mean=0.94991 cells with upper limit below level: 8
  delta=0.05 proposed               cells=306 min=0.9970 at (d,label,c)=(40, 2, 3.0) mean=0.99877 cells with upper limit below level: 0
  delta=0.05 joint_only             cells=306 min=1.0000 at (d,label,c)=(20, 1, 0.0) mean=1.00000 cells with upper limit below level: 0
  delta=0.05 screened_union         cells=306 min=0.9943 at (d,label,c)=(20, 2, 2.91066821) mean=0.99658 cells with upper limit below level: 0
  delta=0.05 exact_pivot_hull       cells=306 min=0.9938 at (d,label,c)=(80, 2, 1.35) mean=0.99764 cells with upper limit below level: 0
  delta=0.05 hybrid                 cells=306 min=0.9937 at (d,label,c)=(80, 2, 2.9) mean=0.99629 cells with upper limit below level: 0
  delta=0.05 revealed_face_only     cells=306 min=1.0000 at (d,label,c)=(80, 2, 0.45) mean=1.00000 cells with upper limit below level: 0
  delta=0.05 revealed_pair_matched  cells=306 min=0.9992 at (d,label,c)=(80, 1, 0.0) mean=0.99965 cells with upper limit below level: 0
  delta=0.05 revealed_gls           cells=306 min=0.9452 at (d,label,c)=(40, 1, 0.6) mean=0.95008 cells with upper limit below level: 3
  delta=0.01 trusted                cells=306 min=0.9879 at (d,label,c)=(80, 2, 3.75) mean=0.98999 cells with upper limit below level: 5
  delta=0.01 proposed               cells=306 min=0.9993 at (d,label,c)=(80, 1, 2.65) mean=0.99976 cells with upper limit below level: 0
  delta=0.01 joint_only             cells=306 min=1.0000 at (d,label,c)=(20, 1, 0.0) mean=1.00000 cells with upper limit below level: 0
  delta=0.01 screened_union         cells=306 min=0.9985 at (d,label,c)=(40, 2, 2.7) mean=0.99930 cells with upper limit below level: 0
  delta=0.01 exact_pivot_hull       cells=306 min=0.9990 at (d,label,c)=(80, 2, 1.05) mean=0.99983 cells with upper limit below level: 0
  delta=0.01 hybrid                 cells=306 min=0.9985 at (d,label,c)=(20, 2, 2.9) mean=0.99927 cells with upper limit below level: 0
  delta=0.01 revealed_face_only     cells=306 min=1.0000 at (d,label,c)=(20, 1, 0.0) mean=1.00000 cells with upper limit below level: 0
  delta=0.01 revealed_pair_matched  cells=306 min=0.9997 at (d,label,c)=(20, 1, 1.35) mean=0.99994 cells with upper limit below level: 0
  delta=0.01 revealed_gls           cells=306 min=0.9881 at (d,label,c)=(80, 1, 3.2) mean=0.98998 cells with upper limit below level: 7
2. hybrid / proposed, covered-quantile radius ratio and median radius ratio
  delta=0.05 d=20: quantile ratio 0.429-0.931 (cells above 1: 0 of 102; largest at label,c=(1, 4.5)); median ratio 0.483-0.931 (above 1: 0)
  delta=0.05 d=40: quantile ratio 0.615-0.949 (cells above 1: 0 of 102; largest at label,c=(1, 4.5)); median ratio 0.573-0.949 (above 1: 0)
  delta=0.05 d=80: quantile ratio 0.694-0.963 (cells above 1: 0 of 102; largest at label,c=(1, 4.5)); median ratio 0.669-0.963 (above 1: 0)
  delta=0.01 d=20: quantile ratio 0.419-0.937 (cells above 1: 0 of 102; largest at label,c=(2, 4.5)); median ratio 0.486-0.937 (above 1: 0)
  delta=0.01 d=40: quantile ratio 0.512-0.953 (cells above 1: 0 of 102; largest at label,c=(2, 4.5)); median ratio 0.574-0.953 (above 1: 0)
  delta=0.01 d=80: quantile ratio 0.730-0.966 (cells above 1: 0 of 102; largest at label,c=(1, 4.5)); median ratio 0.672-0.966 (above 1: 0)
3. cells where a method's covered-quantile radius exceeds the trusted one
  proposed               0 of 612
  joint_only             45 of 612; largest 1.103 at (0.05, 20, 2, 4.5); by (delta,d): {(0.05, 20): 20, (0.01, 20): 25}
  screened_union         0 of 612
  exact_pivot_hull       5 of 612; largest 1.073 at (0.01, 20, 2, 4.5); by (delta,d): {(0.01, 20): 5}
  hybrid                 0 of 612
  revealed_face_only     0 of 612
  revealed_pair_matched  0 of 612
  revealed_gls           0 of 612
4. decisive rows, n r^2 / L at the 1-delta covered quantile (d = 40)
  delta=0.05 c=0 label=1: trusted=18.613, proposed=7.585, screened_union=7.825, exact_pivot_hull=2.938, hybrid=3.180, revealed_pair_matched=3.085
  delta=0.05 c=0 label=2: trusted=18.613, proposed=7.603, screened_union=7.847, exact_pivot_hull=2.952, hybrid=3.194, revealed_pair_matched=4.302
  delta=0.05 c=2.73 label=1: trusted=18.613, proposed=10.430, screened_union=10.824, exact_pivot_hull=5.345, hybrid=5.125, revealed_pair_matched=3.085
  delta=0.05 c=2.73 label=2: trusted=18.613, proposed=10.691, screened_union=10.988, exact_pivot_hull=5.839, hybrid=5.233, revealed_pair_matched=4.302
  delta=0.01 c=3.35 label=1: trusted=13.830, proposed=2.173, screened_union=1.975, exact_pivot_hull=6.164, hybrid=1.975, revealed_pair_matched=2.173
  delta=0.01 c=3.35 label=2: trusted=13.830, proposed=3.030, screened_union=2.754, exact_pivot_hull=6.826, hybrid=2.754, revealed_pair_matched=3.030
5. P(covered and strictly smaller than trusted): smallest over the grid
  delta=0.05 proposed           min=0.9915 at (20, 2, 3.1)  max=1.0000
  delta=0.05 joint_only         min=0.5047 at (20, 2, 4.35)  max=1.0000
  delta=0.05 screened_union     min=0.9936 at (20, 2, 3.25)  max=1.0000
  delta=0.05 exact_pivot_hull   min=0.9938 at (80, 2, 1.35)  max=0.9990
  delta=0.05 hybrid             min=0.9937 at (80, 2, 2.9)  max=0.9997
  delta=0.01 proposed           min=0.9989 at (20, 2, 3.15)  max=1.0000
  delta=0.01 joint_only         min=0.7789 at (20, 2, 3.9)  max=1.0000
  delta=0.01 screened_union     min=0.9984 at (40, 2, 3.14935337)  max=1.0000
  delta=0.01 exact_pivot_hull   min=0.6218 at (20, 2, 4.5)  max=1.0000
  delta=0.01 hybrid             min=0.9985 at (20, 2, 2.9)  max=1.0000
flags present: ['flag_proposed_both', 'flag_proposed_correct', 'flag_proposed_wrong'] | other keys of a method: ['coverage', 'covered_and_smaller', 'covered_q_conf_radius2', 'covers_and_not_larger_than_trusted', 'expected_failures', 'finite_target_radius2', 'joint_at_target', 'joint_limit_target', 'p_small', 'radius_L', 'radius_d', 'tail_resolved', 'target', 'target_unit']
```

## Spot check on 200,000 fresh draws per row (output of spot_2A.py)

(a) quantile among covered draws; (b) a missed draw counted as infinite.

```
delta=0.05 c=0 label=1:  screened_union: coverage 0.9999, (a) 7.842, (b) 7.842;  exact_pivot_hull: coverage 0.9971, (a) 2.949, (b) 2.957;  hybrid: coverage 0.9989, (a) 3.191, (b) 3.195;
delta=0.05 c=0 label=2:  screened_union: coverage 0.9999, (a) 7.844, (b) 7.844;  exact_pivot_hull: coverage 0.9970, (a) 2.950, (b) 2.960;  hybrid: coverage 0.9988, (a) 3.192, (b) 3.196;
delta=0.05 c=2.73 label=1:  screened_union: coverage 0.9954, (a) 10.819, (b) 10.867;  exact_pivot_hull: coverage 0.9977, (a) 5.359, (b) 5.372;  hybrid: coverage 0.9951, (a) 5.120, (b) 5.155;
delta=0.05 c=2.73 label=2:  screened_union: coverage 0.9954, (a) 11.014, (b) 11.072;  exact_pivot_hull: coverage 0.9978, (a) 5.844, (b) 5.856;  hybrid: coverage 0.9950, (a) 5.251, (b) 5.292;
delta=0.01 c=3.35 label=1:  screened_union: coverage 0.9991, (a) 1.975, (b) 1.975;  exact_pivot_hull: coverage 0.9999, (a) 6.145, (b) 6.147;  hybrid: coverage 0.9991, (a) 1.975, (b) 1.975;
delta=0.01 c=3.35 label=2:  screened_union: coverage 0.9993, (a) 2.754, (b) 2.754;  exact_pivot_hull: coverage 0.9999, (a) 6.866, (b) 6.869;  hybrid: coverage 0.9993, (a) 2.754, (b) 2.754;
```

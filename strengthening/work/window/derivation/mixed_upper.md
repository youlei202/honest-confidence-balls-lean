# Finite upper certificate on the ambiguous branch

**Proved here.** The following rule uses the designated nominal label and shell length. It is honest at every translation, orientation and length on both faces. All radii below are squared and scaled by $n/L$. Fix $d=L$, a pair of diagnostic columns $D$ as in the manuscript, and their covariance $C=D^\top\Gamma D$. Let $S=(n/L)(X-\theta\mathbf1^\top)^\top(X-\theta\mathbf1^\top)$, so $H=D^\top SD$ is observed while $S$ serves only to prove the error bound. Write $p=1+\log(6)/L$. For any covariance $G$, symmetric score matrix $E$, positive multiplier $\lambda$, biased coordinate $j$, and mean squared length $b$, put
\[
 R=G^{-1}-2E/\lambda,\quad
 q=(G^{-1}e_j)^\top R^{-1}(G^{-1}e_j)-e_j^\top G^{-1}e_j,\qquad
 T(G,j,b,\lambda,E)=\lambda\{p-\tfrac12\log(\det G\det R)+bq/2\}.
\]
When $R\succ0$, the Gaussian quadratic MGF and Markov's inequality give a failure probability at most $\exp(-L)/6$ for the event $\operatorname{tr}(E S_G)>T$, for the corresponding Gram $S_G$. When $q\le0$, setting $b=0$ gives a threshold valid for every length on that face.

**Proved here.** The two lists of coefficients, one for each possible true face $j$, share a single weight vector $w$ of sum 1. List $j$ supplies a nominal diagnostic score $E_{0j}$ whose threshold $T_{0j}$ uses $C$, the nominal biased column, and the designated shell length. The nominal-face list also has a diagnostic score $E_{fj}$, with uniform threshold $T_{fj}$ on the competing face. In the competing-face list set $E_{fj}=0,T_{fj}=0$ and omit this gate. The remaining matrix
\[
 E_{Jj}=ww^\top-D(E_{0j}+E_{fj})D^\top
\]
has a threshold $T_{Jj}$ valid at every true length on face $j$, using $\Gamma$ and its biased column.

1. If either nominal diagnostic fails, report the whole space.
2. If both nominal diagnostics pass and the competing gate fails, report the reliable-pair GLS ball for the nominal label with squared radius $5s_i$. Its clean-pair noise follows the scaled central chi-squared law. Its failure probability on the nominal face is at most $\exp[-L(5-1-\log 5)/2]<\exp(-L)/6$ at every listed $L$.
3. If all the diagnostic gates pass, center the ball at $Xw$ and use squared radius $U=\max_j(T_{0j}+T_{fj}+T_{Jj})$.

On a true face $j$, when its joint test passes, the last squared error is $w^\top S w\le T_{0j}+T_{fj}+T_{Jj}$ by the matrix identity. A wrong pair selection under the competing face requires its uniform diagnostic to fail. On the nominal shell, a whole-space report requires one of the two nominal tests to fail. A union bound, even counting both joint tests when only one is applicable, stays within the six allocations. For any other true shell a whole-space report always covers. Hence width $\max(5s_i,U)$ is attainable.

**Computed and verified.** CVXPY/Clarabel generates candidate scores by minimizing the maximum sum of thresholds over $w$ and the matrices $\lambda,E$, using positive-semidefinite and exponential cones. The stored decimal coefficients are treated as rationals, with the third weight defined as one minus the first two. Exact rational calculations verify Sylvester's criteria for $R\succ0$ and every nuisance coefficient $q\le0$. The 45-decimal interval evaluation of the logarithms rounds the reported upper bound upward to $10^{-6}$. The script rechecks every upper bound over the whole interval $B\pm10^{-12}$ around the reported decimal nominal length. The target $z$ lies inside the associated $z(B)$ interval. At each endpoint the script computes a 38-place approximate saddle then uses 45-place intervals to enclose the two costs and their weighted gradient residual. The saddle candidate gives the upper bound for $\rho$, and the supporting planes of the convex costs, with the maximum residual times 40 deducted, give a lower bound. The constant suffices since an optimizer with both costs at most 2 has each diagonal $H_{ss}\le8C_{ss}$ from the two clean-column chi-squared bounds. Thus every coordinate entry of the optimizer differs by less than 40 from the displayed candidate. Continuity and strict increase of $\rho$ near contact give the asserted target. For cases further from contact, continuity alone suffices since the certificate holds on the entire interval and the two endpoint values straddle the target.

| $z=3$ | $L=5120$ | $L=20480$ | $L=10^6$ |
|---|---:|---:|---:|
| Label 1 | 2.015629 | 1.985616 | 1.957020 |
| Label 2 | 2.087688 | 2.056822 | 2.027432 |

| $z=8$ | $L=10^8$ | $L=10^{10}$ | $L=10^{12}$ |
|---|---:|---:|---:|
| Label 1 | 1.952480 | 1.952286 | 1.952284 |
| Label 2 | 2.022862 | 2.022409 | 2.022407 |

The 56 rows in mixed_upper.csv cover $z=2,3,4,6$ and $L=80,320,1280,5120,20480,10^6,5\cdot10^6$. The 18 rows in mixed_upper_large.csv cover $z=1.31,1.35,8$. Each file uses an independent certificate for each row. A user can replay the verified inequalities directly via

```sh
PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python mixed_upper.py --check-only mixed_upper_certificates.json
PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python mixed_upper.py --check-only mixed_upper_large_certificates.json
```

The solver runs used `mixed_upper.py` at \(z=3\), \(L=5120,20480\), then \(10^6,5\cdot10^6\); the complete 56-row grid; and the large-\(L\) runs at \(z=1.31,1.35,8\), recycling successful score matrices as alternative certificate choices. Both final JSON outputs were verified independently of the solver by the replay commands above, which must be run inside this folder (they import `finite.py` and read the JSON files by relative path).

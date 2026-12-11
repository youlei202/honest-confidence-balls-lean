> **Status (note added for this repository).** The labels "Proved here", "Checked here" and "Computed" below are the author's own classification and predate the independent line-by-line review (`../review/AUDIT.md`, summarised in `../comparison.md`). That review accepts the architecture and the constants, finds gaps in steps 3 and 5 of the proof (Section 4), notes that the statement never displays \(z_n\) (its definition, with the exact \(v=d/L\), is in `../README.md`), and lists five lemmas still to be written, including the transfer from confidence balls to the test. It is therefore not a finished theorem. The statement is for the worked design, \(d/L\to1\), bias length approaching the label's contact, a finite limit of \(z_n\), and a fixed squared cap strictly between \(F_i\) and \(M_i\). The 210 finite-sample brackets of Section 2 (`brackets.csv`) have been checked by nobody but their author; the limit statement does not use them.

# The limiting height inside the identification window

**Proved here.** For the worked design the window contains a second, sharp threshold. Its position is the same for both labels, \(z_c\simeq1.29608021639304\). If \(z_n\to z<z_c\), the separate squared width tends to the revealed height. If \(z_n\to z>z_c\), it tends to the closed mixed height. If \(z_n\to z_c\), the set of possible limiting widths is the **entire closed interval** between those heights. This last statement holds already with \(d=L\). The limits off the threshold hold for \(d/L\to1\) with the centering \(z_n\) of the manuscript's window theorem (not displayed in this report; see the note above).

| Reliable registry | Revealed height \(F_i\) | Closed mixed height \(M_i\) |
|---|---:|---:|
| 1 | 0.53574261 | 1.95154879 |
| 2 | 0.74450162 | 2.02182178 |

**Computed in floating point.** These are evaluations of the finite-dimensional programs in part 3. The threshold is determined by diagnostic testing. The two heights on a given label are determined by confidence-ball geometry.

## 1. The benchmark and the finite criterion

**Manuscript.** Set \(L=\log(1/\delta)\), \(v=d/L\), \(f=3-i\), \(A_i=\{0,i\}\), and \(B=n\|b_f\|^2/L\). A procedure, possibly randomized, must cover \(\theta\) with probability at least \(1-\delta\) at every state in \(\Theta_{A_1}\cup\Theta_{A_2}\). On the nominal orbit \((i,B)\) the *same event* must include coverage and radius at most \(R\), uniformly over translations and bias directions. The separate infimum gives \(W_{i,n}(B)=n\inf R^2/L\). Its designer may use \(i,B\). See supplement, definition at lines 979–988, and (th:labelbias), lines 1040–1057.

**Manuscript, derivation checked here.** In units \(\sqrt{n/L}\) use the all-study GLS observation \(X\) and whitened differences \(Z\). Their noises are independent with covariances \(sI_d/L\) for \(X\) and \(I_2/L\) per row for \(Z\). Here \(s=(\mathbf1^T\Gamma^{-1}\mathbf1)^{-1}\), \(\alpha=s\Gamma^{-1}\mathbf1\), \(D=(e_1-e_0,e_2-e_0)\), \(C=D^T\Gamma D\), and \(a_f=C^{-1/2}e_f\) in the two-column coordinates. For orbit \(\ell=(i,b)\), write \(H'=Z^TZ\). Directly averaging the Gaussian likelihood over a uniform direction \(U\) gives, relative to central \(P_0^{H'}\),
\[
 f_\ell(H')=e^{-Lb\|a_f\|^2/2}\psi_d(L\sqrt{b a_f^TH'a_f}),\qquad \psi_d(t)=E e^{tU_1}.
\]
Given the data, the conditional law of \(U\) has tilt proportional to \(\exp(L\sqrt b\,U^TZa_f)\). In the frame of \(Z(H')^{-1/2}\) an offset has planar coordinates \(x\in\mathbb R^2\) and perpendicular length \(l\ge0\). Direct expansion of the error of \(X+\text{offset}\) gives the conditional coverage
\[
 p_\ell(t,x,l,H')=E_{U\mid Z}\Pr\!\left\{\chi^2_d\!\left(\frac Ls[\|x\|^2+l^2+\alpha_f^2 b+
 2\alpha_f\sqrt b(x^TU_{1:2}+lU_3)]\right)\le Lt^2/s\right\}.
\]
The unweighted density of the first three coordinates is proportional to \((1-\|u\|^2)^{(d-5)/2}\) for \(d\ge4\). This verifies the normalizations, the cross-term sign and the three-dimensional direction integral in (lb:finite), supplement lines 1691–1723.

**Manuscript, derivation checked here.** Let \(u\) denote a proposed *squared* width. Put radius cap \(w_\ell=\sqrt u\) on just the nominal orbit and \(w_\ell=\infty\) elsewhere. For a finite prior \(\pi\), write \(P_\ell=\pi_\ell f_\ell(H')\), and let \(\mathcal T\) be the finite caps on its support. The optimal success averaged over this prior is
\[
 S(\pi,w)=\int\max\left\{\sum_{w_\ell=\infty}P_\ell,\quad
 \max_{t\in\mathcal T}\sup_{x\in\mathbb R^2,\ l\ge0}
 \sum_{\ell:w_\ell\ge t}P_\ell p_\ell(t,x,l,H')\right\}dP_0^{H'} .
\]
Here the supremum is over all \(x\in\mathbb R^2\) and \(l\ge0\), and an empty finite maximum is omitted. A report above the sole finite cap may be replaced by the whole space, a smaller report by a concentric ball of the cap radius. The minimax joint failure is \(V_L(u,B)=1-\inf_\pi S(\pi,w)\), so \(W_{i,n}(B)=\inf\{u: V_L(u,B)\le e^{-L}\}\). At the shared zero state the smaller cap applies. See (lb:finite), supplement lines 1720–1758.

**Checked here.** Translation averaging replaces the anchor input to the offset kernel by an independent expanding uniform cube. At each finite list of orbits the integrated total variation error tends to zero, uniformly under rotations on that list. Haar averaging then permits the preceding orbit calculation. The stabilizer of the two diagnostic columns is transitive on perpendicular offsets of given length. Compactify finite offsets by a point representing the whole space for the one-cap problem. The nominal success set is a compact ball for fixed latent error and the coverage-only success set also contains the point at infinity. Statewise risk is lower semicontinuous on compact randomized kernels by bounded continuous approximation. Finite minimax followed by the finite-intersection property gives the full supremum over finite priors, including feasibility at a fixed cap. This checks the steps relying on (pr:loc), supplement lines 208–225, and (pr:profilefeasible), lines 184–196, with the compact-kernel justification at lines 158–163. The integral is optimized **after** observing the Gram. The exact failure budget remains \(e^{-L}\).

## 2. Finite-sample brackets

**Computed in floating point using the inequalities below.** All entries are finite-sample bounds on \(W_{i,n}(B)\) for \(d=L\). For each label and row, \(B\) is chosen by solving \(\rho=1-(z+\tfrac12\log L)/L\). The output [brackets.csv](brackets.csv) gives both endpoints and their source for 210 label–dimension–window combinations. Each bracket compares bounds on the same shell. In the large-dimensional calculations the upper certificate covers an interval of squared lengths enclosing that shell.

| \(L=d\) | \(z\) | Label 1 | Label 2 |
|---:|---:|---:|---:|
| 80 | −1 | [0.496540, 0.523154] | [0.687414, 0.729564] |
| 320 | 3 | [1.660821, 2.157412] | [1.754407, 2.228788] |
| 1,280 | −1 | [0.531228, 0.535907] | [0.738188, 0.744727] |
| 1,280 | 3 | [1.709320, 2.068675] | [1.805197, 2.142332] |
| 20,480 | 1.2 | [0.535398, 0.535781] | [0.744020, 0.744554] |
| 20,480 | 2 | [1.731354, 1.983884] | [1.828098, 2.055042] |
| 20,480 | 3 | [1.736594, 1.985616] | [1.833656, 2.056822] |
| 100,000 | 1.2 | [0.535664, 0.535751] | [0.744392, 0.744512] |
| 327,680 | 1.28 | [0.535717, 0.535747] | [0.744466, 0.744508] |
| 327,680 | 1.29 | [0.535717, 0.535750] | [0.744466, 0.744511] |
| 327,680 | 1.30 | [0.384996, 2.153543] | [0.384996, 2.153543] |
| \(10^8\) | 8 | [1.945439, 1.952480] | [2.015037, 2.022862] |
| \(10^{10}\) | 1.31 | [1.950125, 1.952285] | [2.020349, 2.022408] |
| \(10^{12}\) | 1.30 | [1.951402, 1.952284] | [2.021669, 2.022407] |
| \(10^{12}\) | 8 | [1.951479, 1.952284] | [2.021744, 2.022407] |

**Proved here, finite lower bounds.** On the revealed side an explicit two-point prior on the nominal face charges wide reports to the nominal length and small reports to a second length. In trusted-pair coordinates the observed squared diagnostic length is \(y\), and the unobserved projected error has squared length \(VU\sigma^2 S/y\), with \(Q,U,S\) independent Gaussian, central chi-squared and noncentral chi-squared variates as specified in [revealed_lower.md](revealed_lower.md). The proof integrates finite boxes where this loss exceeds the cap, using the exact Jacobian \(dS/dy\) and reflection. For example, at \(L=327680,z=1.29\), label 1 uses equal masses on squared lengths 9.9182025608 and 15.4168343317, and label 2 on 8.4717980207 and 13.3357780695. The log Bayes failure lower bound exceeds \(-L\) by 0.04 at the recorded widths.

**Proved here, finite lower bounds near the mixed height.** Use three orbits, one nominal, one strictly feasible alternative on its face, and the competing length at the saddle. Take a common diagnostic box and, for each alternative, a box of three additional full Gram entries. Choose \(S_j\) at the center and bound each actual Gram below by \(\kappa_j S_j\) using the relative minimum eigenvalue at the vertices. For every projected affine weight at least one full fiber has squared loss above every cap smaller than \(g(p\kappa_i S_i+(1-p)\kappa_f S_f)\). A perpendicular offset saves at most one random coordinate squared. For any fixed squared loss margin \(\eta\), the conditional miss fraction is at least \(1-K/[(d-2)\eta]\), where \(K\) bounds the squared anchor norm on both boxes. At each diagnostic integrate the minimum of the weighted nominal density and the two weighted fiber-density lower bounds times their miss factors. This yields a bound on (lb:finite) for every center, randomized or deterministic. At \(L=10^{12},z=1.30\) the nominal, additional true-face and competing squared lengths are approximately \((9.91842661819,8.87788241087,6.51981501949)\) on label 1 and \((8.47198940303,7.88380339761,7.63295416915)\) on label 2. The three prior masses in that order are \((0.4999995,0.000001,0.4999995)\). The full calculation and its exact finite-density lower envelopes are in [three_state.md](three_state.md). More economical two-orbit bounds at moderate \(L\) compare the two projected posterior centers. Their full-cell lower sums are given in [finite.md](finite.md).

**Proved here, finite upper bounds.** On the revealed side the rule accepts the designated label on a quadratic diagnostic test. It also checks a scalar diagnostic upper gate. On acceptance it uses the trusted-pair estimator plus a specified multiple of the residual diagnostic. Otherwise it reports the whole space. A Gaussian quadratic tilt with zero coefficient on the unknown squared length bounds its own-face miss uniformly. A competing miss requires false label acceptance. On the mixed side a rule uses two nominal diagnostic gates, a competing gate, a single fixed mixed center, and the trusted-pair ball. For each true face the squared loss of its mixed center is the sum of diagnostic scores and one joint Gaussian quadratic score. Their exact MGFs give the reported cap. The gate thresholds, centers and allocations are specified in [revealed_lower.md](revealed_lower.md), [finite.md](finite.md) and [mixed_upper.md](mixed_upper.md), with the large-dimensional mixed-rule parameters in [mixed_upper_large_certificates.json](mixed_upper_large_certificates.json).

**Numerical accuracy.** The finite integrals use log probabilities or ratios to \(e^{-L}\). Dropping the complement of the boxes and replacing integrands by analytic lower envelopes can only lower a bound. The gap between the endpoints is uncertainty about the optimum and can be much larger than rounding error. For the moderate-dimensional two-orbit calculation, independent 50-decimal checks found maximum chi-square log-tail error \(1.34\times10^{-10}\) and saddle residual below \(10^{-14}\) in the checked cases. The same-face lower boxes were checked at 55 decimal digits, with log-budget margin 0.04 to \(10^{-6}\). For the three-state rows at \(z=1.30\) the log-budget margins are 0.00173 and 0.00188. Changing the precision in the three-state calculations changed the other reported heights by less than \(5\times10^{-16}\). Large mixed upper certificates check matrix domains and nuisance signs in rational arithmetic and round logarithms outwards at 45 decimal places. The remaining numerical bounds use floating-point validation. Full numerical interval certification of the lower integrals has not been established.

## 3. The limit and its constants

**Manuscript definitions.** The design in (eq:ms-example), supplement lines 805–810, has
\[
 \Gamma=\begin{pmatrix}1&1/20&0\\1/20&1/8&1/40\\0&1/40&1/5\end{pmatrix},\qquad
 C=\begin{pmatrix}41/40&39/40\\39/40&6/5\end{pmatrix}.
\]
In this part \(H\) is the **unwhitened** Gram of the two differences, in ordinary coordinates \((H_{11},H_{12},H_{22})\). The gradient with respect to \(H_{12}\) includes both symmetric matrix positions. Write \(N_0(H)=N_{v,i}(H,B)\), \(N_1(H,b)=N_{v,f}(H,b)\), and \(J_1=\min_b N_1\). Subscripts 0 and 1 index the nominal and competing hypotheses. All derivatives below can be taken in the radial expression
\[
 N(H,b)=\mathcal W_{v,C}(H)+bh_j/2-A_v(\sqrt{b z_j}),\qquad
 h_j=e_j^TC^{-1}e_j,\quad z_j=e_j^TC^{-1}HC^{-1}e_j,
\]
with \(j\) the biased column on the specified face and \(A_v(a)=\max_{|u|<1}[au+(v/2)\log(1-u^2)]\). The minimizer on the competing face has length \(b_0=(z_j-vh_j)_+/h_j^2\). See (lb:radial), supplement lines 1245–1270. At the minimizer \(H_B\) of \(\max(N_0,J_1)\), both costs equal \(\rho\), and \(\nabla J_1=-t n\), where \(n=\nabla N_0\ne0\) and \(t>0\). The smooth, unique moving saddle and the positive competing length in a neighborhood of contact are justified in the supplement, lines 1596–1610.

**Manuscript definitions.** For \(m\) columns, \(\mathcal W_{v,G}(S)=[\operatorname{tr}(G^{-1}S)-mv-v\log\det(G^{-1}S/v)]/2\) on positive definite matrices. The contact is the maximum of \(B\ge0\) subject to a common \(H\succ0\) with \(N_0(H)\le1\) and \(J_1(H)\le1\). See (eq:ms-profile), supplement lines 669–684, and (lb:contact), lines 1008–1013.

**Proved here.** The constants below are evaluated at \((v,B)=(1,B_i^*(1))\) unless they are used to construct a moving test, in which case they use the current \((v,B)\). Let \(E\) be any orthonormal frame in \(n^\perp\). Define
\[
 A=E^T N_{0,HH} E,\quad Q=E^T N_{1,HH}E,\quad h=E^T N_{1,Hb},\quad k=N_{1,bb},\qquad
 R=\frac{Q+tA}{1+t},\quad r=h^TR^{-1}h ,
\]
with the derivatives of \(N_1\) at \((H_B,b_0)\) holding length fixed where indicated. Define
\[
 \lambda=\begin{cases}0,&r\le k,\\ (1+1/t)(1/k-1/r),&r>k,\end{cases}
 \quad U=R-\lambda hh^T/(1+t),\quad V=R+t\lambda hh^T/(1+t).
\]
For each hypothesis \(j=0,1\), use its own axial invariant \(z_{\rm ax}\), length \(b=B,b_0\) respectively, and put
\[
 \theta_j=\frac{2\sqrt{b z_{\rm ax}}}{v+\sqrt{v^2+4b z_{\rm ax}}},\qquad
 d_j=\frac{v^{3/2}}{2(2\pi)^{3/2}|H_B|^{3/2}\|n\|\sqrt{1-\theta_j^4}} .
\]
The complete test constant and the threshold are
\[
 a=\frac{2\pi d_0}{\sqrt{\det U}},\qquad b'=\frac{2\pi d_1}{t\sqrt{\det V}},\qquad
 C_* = a^{t/(1+t)}(b')^{1/(1+t)},\qquad z_c=-\log C_* .
\]

**Proved here.** Write \(F_i=F_{1,i}(B_i^*)\) and \(M_i=M_{1,i}(B_i^*)\) at the closed constraints. These are precisely the optimization over one full Gram and the optimization over two full Grams and a mixture weight in (lb:mixed), supplement lines 1014–1037. Explicitly the full face cost is the minimum over \(0\prec T\preceq S\) of \(\mathcal W_{1,\Gamma}(T)+\operatorname{tr}[\Gamma_{A_jA_j}^{-1}(S-T)_{A_jA_j}]/2\), the diagnostic is \(D^TSD\), and \(g(S)=(\mathbf1^T S^{-1}\mathbf1)^{-1}\). Each feasible full Gram has cost at most one and its diagnostic has nominal cost at most one. For \(M_i\) the two diagnostics agree. These prescriptions give finite-dimensional definitions of both heights. Their strict ordering for the worked design follows from (cor:labels-jump), supplement lines 1449–1458.

**Proved here.** *[Independent review (`../review/AUDIT.md`): correct after a fix, namely displaying the definition of \(z_n\) with the exact \(v=d/L\), and after closing the gaps in steps 3 and 5 below.]* Whenever \(v\to1\), \(B_n\to B_i^*(1)\), and \(z_n\to z\in\mathbb R\), for **every fixed squared cap** \(F_i<u<M_i\),
\[
 \boxed{\displaystyle e^L V_L(u,B_n)\ \longrightarrow\ C_* e^z .}
\]
In particular \(W_{i,n}(B_n)\to F_i\) if \(z<z_c\), and \(W_{i,n}(B_n)\to M_i\) if \(z>z_c\). At \(z=z_c\) the possible subsequential limits form \([F_i,M_i]\). The constant-risk limit continues to hold at \(z_c\), where it equals one at every strictly intermediate cap.

**Computed in floating point.** The two contact equations, the three opposing-gradient equations, and the two different tangent charts in [check_constants.py](check_constants.py) give the following. Running at 38 and 70 decimal places gave agreement better than \(10^{-34}\); double-precision analytic Hessians gave the same threshold within \(10^{-10}\).

| Quantity | Label 1 | Label 2 |
|---|---:|---:|
| \(B_i^*\) | 9.918426618331 | 8.471989403158 |
| \(b_0\) | 6.519815019582 | 7.632954169266 |
| \(t\) | 1.002105657955 | 1.002105657955 |
| \(r/k\) | 1.001881145533 | 1.001881145533 |
| Least-favorable variance in \(\sqrt L(b-b_0)\) | 0.023270142286 | 0.031894353258 |
| \(C_*\) | 0.273602155112103 | 0.273602155112103 |
| \(z_c\) | 1.296080216393043 | 1.296080216393043 |

**Proved here.** Equality of the two testing constants is exact. After division by their marginal noise standard deviations, the two diagnostic columns have equal variances and interchangeable correlation structure. Exchanging the columns and rescaling the two squared lengths preserves the diagnostic testing problem, including its profiled competitor. Equivalently, in whitened coordinates an orthogonal map interchanges the two unit mean directions. The GLS anchor coefficients enter the heights, which therefore can differ across labels.

**Computed in floating point.** For the table at the top, the scalar revealed optimization in [revealed_lower.md](revealed_lower.md) gives \(F_1=0.53574260750\) and \(F_2=0.74450162190\). The manuscript's conic program at our contact lengths independently gives 0.53574258879 and 0.74450160913. For the mixed height the competitor slice is a singleton. In GLS coordinates we solved for the first row of the maximizing true-face Gram, its positive support multiplier and the interior mixture weight. The squared loss at the optimal mixed affine weights supports the convex true-face slice, and the derivative in the mixture weight equates its two face losses. These are sufficient global optimality conditions, since every mixture is bounded above by its loss at those same affine weights. The refined values are \(1.95154879396,2.02182178290\). Independent fixed-weight conic solves gave \(1.95154879250,2.02182178255\). Main Table (p:table), lines 290–299, reports 1.95153 and 2.02179. Its accompanying program prints the lower endpoint of an outer mixture search with default gap tolerance 0.0002. Both numerical differences are within that tolerance.

## 4. Proof

1. **Proved here, local densities.** *[Independent review: correct after evaluating \(d_0,d_1,t,A,Q,h,k\) at the moving \((v_n,B_n)\), as `upper.md` does.]* Use the moving saddle, including its moving normal, and set
   \[
   x=L n^T(H-H_B),\qquad y=\sqrt L E^T(H-H_B),\qquad g=\sqrt L(b-b_0).
   \]
   Stirling's formula in the exact two-column Wishart density gives leading prefactor \(L^{3/2}v^{3/2}/[2(2\pi)^{3/2}|H|^{3/2}]\). The spherical likelihood has amplitude \((1-u^2)^{-3/2}\) after extracting the exponent \(L[\sqrt{bz_j}u+(v/2)\log(1-u^2)]\). At its maximizer \(\theta_j\) the Hessian is \(-v(1+\theta_j^2)/(1-\theta_j^2)^2\). Gaussian integration and the spherical normalizing constant leave the factor \((1-\theta_j^4)^{-1/2}\). The maxima are uniformly interior with strictly negative curvature in a compact neighborhood of contact. The Jacobian is \(L^{-2}/\|n\|\). Dividing the two measures by \(L^{-1/2}e^{-L\rho}=e^{-L}e^{z_n}\) therefore gives the respective local densities to relative error \(1+o(1)\),
   \[
   d_0 e^{-x-y^TAy/2},\qquad
   d_1 e^{tx-(y^TQy+2g h^Ty+kg^2)/2}.
   \]
   The expansion is uniform for \(|x|\le L^{1/5}\), \(\|y\|\le L^{1/10}\), \(|g|\le K L^{1/10}\) for fixed \(K\). Smooth third derivatives there give exponent error \(O(L^{-1/5})\), including the discarded normal cross terms.

2. **Proved here, local minimax test.** Accept the nominal label when
   \[
   x\le c+\frac{y^T(Q-\lambda hh^T-A)y}{2(1+t)},\qquad c=\frac{\log(a/b')}{1+t}.
   \]
   The nominal rejection integral is \(a e^{-c}\). The competing acceptance integral at shift \(g\) is
   \[
   b'e^{tc}\exp[-g^2(k-h^TV^{-1}h)/2].
   \]
   These expressions follow by integrating first in \(x\) and then in \(y\). Joint convexity of the competing rate gives \(Q-hh^T/k\succeq0\), with \(k>0\) by the radial derivative; \(A\succ0\) by the central Wishart curvature. Hence \(r<(1+t)k\), \(0\le\lambda<1/k\), and both Gaussian integrals exist. The rank-one inverse formula gives \(k-h^TV^{-1}h\ge0\), with equality when \(\lambda>0\). The worst two errors thus equal \(C_*\).

   To prove optimality, take a point mass at \(g=0\) when \(r\le k\). Otherwise give \(g\) a centered normal prior of variance \(\lambda/(1-k\lambda)\). Integration replaces \(Q\) by \(Q-\lambda hh^T\) and multiplies the competing density by \(\sqrt{1-k\lambda}\). Choose label prior odds so that the displayed boundary is the likelihood-ratio boundary. Pointwise minimization of the two weighted error densities gives exactly this test. Its integrated risk is \(C_*\), because the competitor error is constant on the support of the chosen prior. The integral of the minimum is finite although both untruncated local measures have infinite total mass. On a compact data box the truncated length mixture can be approximated by a finite discrete mixture uniformly. Increasing truncation radii recovers the lower bound by monotone convergence of the unnormalized mixtures, with their missing mass then tending to zero. This also explains why comparing just the minimizing competing length gives an incorrect sharp calibration in this design.

3. **Proved here, uniform test in the original experiment.** *[Independent review: gap. The polynomial prefactor bound is used for all bounded competing lengths but is justified only for lengths bounded away from zero; see `../review/AUDIT.md`, Sections 1 and 2.2.]* Use the displayed test in the growing data box of step 1. Outside it accept the nominal label if \(N_0\le J_1\) and \(H\) belongs to a sufficiently large fixed compact subset of the positive definite cone. The nominal probability outside that compact has exponent greater than one, by the Gaussian upper trace tail and the central chi-square lower tail for any column direction, followed by a finite directional net. On the compact, away from a fixed contact neighborhood the maximum of the two rates exceeds \(\rho+\epsilon\) by uniqueness. Near the saddle, the supporting planes give control by \(|n^T(H-H_B)|\), and their convex combination canceling the gradient retains positive quadratic curvature from \(N_0\). Thus
   \[
   \max(N_0,J_1)\ge\rho+c_1(|n^T(H-H_B)|+\|H-H_B\|^2)
   \]
   with uniform \(c_1>0\). On a wrong exterior decision the appropriate orbit pays this maximum or more. The gap outside the growing box is at least \(c_2L^{-4/5}\), absorbing all finite-dimensional polynomial factors.

   Unbounded competing lengths have uniformly negligible probability on the compact by a Gaussian projection along the mean. For bounded lengths outside a fixed neighborhood of \(b_0\), strict uniqueness gives a fixed gap in the local box. Within that neighborhood the minimizing length at \(H\) differs from \(b_0\) by \(O(L^{-2/5})\), \(J_1\ge\rho-O(L^{-4/5})\), and the positive second length derivative penalizes the squared displacement from the minimizer. Consequently \(|g|>K L^{1/10}\) contributes \(o(e^{-L})\) for a large constant \(K\). For all remaining shifts the uniform Taylor estimates and the full Gaussian error integrals bound the error from above by \(e^{-L}e^{z_n}(C_*+o(1))\). In particular a continuum of nuisance lengths is covered. Further details of the patch and the prefactors are in [upper.md](upper.md).

4. **Proved here using the manuscript's bounds, attainable widths.** Rejecting the designated label reports the whole space. On acceptance use a single-face honest ball at failure probability \(e^{-L}/L^2\). Under the level change \(L'=L+2\log L\), its dimension ratio still tends to one and the rescaled nominal squared length is \(BL/L'\to B_i^*\). The single-face upper construction and the revealed limit imply joint success at any fixed \(u>F_i\) at its allocated level, eventually. At every other length on the same face it has the corresponding coverage guarantee. Under the competitor a miss requires acceptance. Addition of the single-face error costs \(o(e^{-L})\). This proves the risk limsup bound for all intermediate caps. On every moving shell in question the revealed lower bound and the closed mixed upper bound also give \(F_i\le\liminf W\le\limsup W\le M_i\). See supplement (th:labelbias), lines 1107–1129, 1578, and the single-face uniform formula (th:allorbits), lines 909–920.

5. **Proved here, why a ball cannot improve on the local test.** *[Independent review: gap. The finite list of orbits must be fixed before the invariance reduction; the uniform conditional concentration of the full Gram on fixed boxes is asserted in one clause; the check that the mixture weight lies strictly in \((0,1)\) is missing. See `../review/AUDIT.md`, Sections 1, 2.1 and 5.]* Fix \(F_i<u<M_i\). The competing full slice at contact has the single positive definite Gram \(S_f^*\). Its unique diagnostic-cost minimizing lift and conditional concentration are given in the supplement, lines 1640–1660. On bounded \((x,y,g)\) the same assertion is uniform, since the spherical tilt and its unique interior maximum vary continuously, as does the independent GLS lift. The nominal-face profiled diagnostic cost is strictly below one. By strict perturbation at the same diagnostic there exist a true-face Gram \(S_i\) of cost strictly below one, \(p\in(0,1)\), and a fixed \(\epsilon>0\) with \(g(pS_i+(1-p)S_f^*)>u+4\epsilon\). See supplement, lines 1662–1672. This witness comes from the **whole true face**. In general its length need not be the nominal shell length.

   For a small report project the center onto the affine span of the observations, obtaining affine weights \(w\). After invariance reduction the randomized law of those weights and of being small depends only on \(H\). Consider the small actions with \(w^TS_f^*w\le u+2\epsilon\). The mixture gap implies \(w^TS_iw>u+4\epsilon\), and these weights are bounded by positive definiteness of \(S_f^*\). The same strict loss persists throughout a true-face full-Gram neighborhood. The fixed-length witness supplied by (lem:ms-profile), supplement lines 686–699, has joint density there at least \(e^{-(1-\gamma)L}\) for some fixed \(\gamma>0\). Reflection forces at least half of those actions to miss. On any bounded local data box, a rule of maximal risk \(O(e^{-L})\) can therefore give such actions only \(O(L^2e^{-\gamma L})\) integrated Lebesgue mass in \((x,y)\), since the additional Gram coordinates range over a fixed box. Rules nearly attaining the infimum have this risk bound by step 4.

   Every remaining small action has projected competing loss above \(u+2\epsilon\). Conditional concentration near \(S_f^*\) preserves a fixed gap uniformly over those weights by the relative positive definite matrix inequality. Conditional on the full Gram the off-span unit direction is uniform in dimension \(d-2\). If the proposed perpendicular displacement has length \(l\), its change of squared loss is \(l^2+2l\xi\ge-\xi^2\), where \(E\xi^2=O(1/d)\) on compact full Grams, uniformly in the action. Thus the conditional competing miss fraction for these small actions is \(1-o(1)\). This improvement on the factor one half is needed to obtain the constant.

   A wide action already fails on the nominal orbit. On every fixed local box the probability, given \(H\), of a small report therefore defines a randomized binary test whose nominal and competing local errors lower-bound the respective ball risks up to \(o(e^{-L})\). Equivalently, against any finite approximate length prior in step 2 the ball pays at least the integral of the smaller weighted density on that box, up to this error. The strict true-face witness enforces the preceding exception estimate. Taking the limit, increasing the boxes and approximating the Gaussian prior proves the matching risk lower bound. This completes the proof of the displayed risk limit. Comparing it with the exact budget proves the two width limits under the strict inequalities in \(z\).

6. **Proved here, critical cluster set.** At fixed \(d,L\), \(B\mapsto W_{i,n}(B)\) is continuous on positive lengths. For each rule, its maximal risk is the larger of its uniform coverage risk over every length and its nominal joint failure at \(B\). The first quantity is independent of \(B\). The second is continuous in \(B\), uniformly in the rule, by total variation continuity of the Gaussian laws, also uniform over orientations and translations. Taking the infimum preserves this continuity. Compact-kernel attainment from part 1 yields lower semicontinuity of the width by testing any smaller cap. For upper semicontinuity, take a feasible cap and enlarge its radius strictly. On the nominal orbit the equivariant rule makes finite reports with positive probability. Conditional on its diagnostic and finite offset, the independent Gaussian GLS noise has an everywhere-positive density, so radius inflation strictly increases nominal success. Randomize to the whole space with a sufficiently small positive probability. This retains strict nominal slack and decreases every coverage-only failure by a common factor. The enlarged radius is therefore feasible on neighboring shells.

   By \(\rho'>0\), on the sequence \(d=L\) choose shells with \(z_n=z_c\pm1/m\). For each fixed \(m\) the two widths approach opposite endpoints. Choose successive blocks of \(L\) large enough for errors less than \(1/m\) and let \(m\to\infty\). Both endpoints are attainable limits with \(z_n\to z_c\). For each interior height, finite-sample continuity supplies a shell between those two shells with exactly that width, eventually. Its \(z_n\) lies between the specified values. Step 4 excludes limits outside the interval. This establishes the critical statement even when only integer \(L=d\) are used.

## 5. Checks, scope and reproducibility

**Proved here using the manuscript derivative.** The factor \(C_*e^z\) tends to zero on the revealed side and diverges on the mixed side. The endpoint heights agree with the two unbounded-window conclusions proved directly in the supplement, lines 1583–1594. At \(d=L\) the bounded-window condition gives
\[
 B_n=B_i^*(1)-\frac{\tfrac12\log L+z_n}{L\rho'_{1,i}(B_i^*(1))}
       +O((\log L)^2/L^2).
\]
The derivative is \(\partial_B N_0\,t/(1+t)\), by the moving-saddle equations (supplement lines 1596–1610). This gives \(\beta_1=4.80498530419\), \(\beta_2=4.10425828066\), computed in floating point. For \(d=L+O(1)\), using the actual \(v\) shifts the center by \(O(1/L)\) in squared length. The constant-level threshold lies at \(z_c\) within that window.

**Finite check.** The large-\(L\) low-side brackets at \(z=1.28,1.29\) contain both corresponding revealed heights. At \(z=1.30,1.31,8\) the large-\(L\) high-side brackets contain the corresponding mixed heights and exclude the revealed ones. At \(L=80,z=-1\), the finite upper bounds lie below the limiting revealed heights. A finite upper chi-square quantile divided by \(L\) can already be smaller than its asymptotic constant at this dimension. The theorem concerns convergence, and the rows at \(L=1280,20480,100000\) exhibit the approach. Likewise the wide finite bracket at \(L=327680,z=1.30\) records limited power of those particular certificates. The higher-dimensional three-orbit lower bound at the same \(z\) resolves the side.

**Not established.** The cluster-set theorem answers the quantifier \(z_n\to z_c\). The limit, if any, on the more restrictive sequence defined by the identity \(z_n=z_c\) at every index is open in this report. That would require matching the next terms of the finite minimax risks, including the costs of enforcing the confidence ball near its limiting contacts. No estimate of the convergence rate of the width throughout this thinner region is claimed.

**Files and reproduction.** References of the form "supplement, lines N" and "Main Table" are to the manuscript's supplement and main text, which are not part of this repository. The annexes document their own parameters and proof checks.

- Manuscript sources used (read only): the main text, the supplement, and the manuscript's companion programs `label_bias_frontier.py`, `label_contact_geometry.py`, `verify_label_bias.py`, `check_multisource_frontier.py`, `check_all_bias_profiles.py` and `auxiliary_confidence_balls.py`; the last two were imported for an independent conic check. Files named `label_bias_frontier.py`, `label_contact_geometry.py` and `auxiliary_confidence_balls.py` are in this repository under `simulations/code/`. The manuscript's certificate JSON was not needed for this calculation.
- Annexes in this folder: `upper.md`, `finite.md`, `revealed_lower.md`, `mixed_upper.md`, `three_state.md`.
- Programs: `check_constants.py`, `finite.py`, `verify_finite.py`, `revealed_lower.py`, `revealed_two.py`, `revealed_upper.py`, `mixed_upper.py`, `three_state.py`, `collect_brackets.py`.
- Finite calculation records: `finite.csv`, `finite_fine.csv`, `finite_z8.csv`, `finite_check.txt`, `revealed_lower.csv`, `revealed_two.csv`, `revealed_upper.csv`, `revealed_upper_large.csv`, `mixed_upper.csv`, `mixed_upper_large.csv`, `mixed_upper_130.csv`, `mixed_upper_certificates.json`, `mixed_upper_large_certificates.json`, `three_state.csv`, `three_state_fine.csv`, `three_state_edge.csv`, `three_state_130.csv`, `brackets.csv`.
- The programs were run with `python` and `PYTHONDONTWRITEBYTECODE=1`, using NumPy, SciPy, mpmath, CVXPY/Clarabel and SymPy. Short inline Python calls, not kept, evaluated the contact stationarity equations, independent Hessians, full-precision repeats, finite-prior boxes, the manuscript's fixed-proportion and revealed conic programs, table merges and artifact checks. The mixed-upper JSONs were also replayed without the optimizing solver.
- The main lower computations can be reproduced with `three_state.py --levels 1000000 100000000 10000000000 1000000000000 --z 8`; `three_state.py --levels 10000000000 1000000000000 --z 1.35 2 3 --fine`; `three_state.py --levels 10000000000 1000000000000 --z 1.31 --digits 65 --fine --cells 1536`; and `three_state.py --levels 1000000000000 --z 1.30 --digits 65 --fine --cells 4096 --tiny-prior`. The corresponding large upper for 1.30 reuses each 1.31 rule at \(L=10^{12}\) and rechecks that its certified interval in \(B\) also brackets 1.30. `check_constants.py` reproduces the threshold and mixed heights. `collect_brackets.py` joins the available finite bounds. Detailed smaller-grid and upper-certificate replay instructions accompany the respective annexes.

**Summary.** Proved here: the intermediate-cap risk asymptotic, the two off-threshold heights and the full critical cluster set for the worked design. Computed: the threshold, endpoint heights, centering derivatives and finite-prior/finite-rule brackets. The exactly tuned critical sequence remains unresolved; no conjecture about its height is needed for the stated limit theorem. (See the status note at the top: the independent review finds gaps in steps 3 and 5 and lists five lemmas still to be written.)

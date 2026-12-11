# A finite single-orbit width certificate

**Proved here.** Reveal the nominal label and use a point prior on its squared length \(B\). After the translation reduction of supplement Proposition pr:loc (lines 206–224), the independent clean contrast can be absorbed into the rule's ancillary randomization. The trusted estimate has error \(E\sim N(0,V I/L)\) with \(V=s_i\). Its one remaining standardized diagnostic is
\[
 Y=m u+(k/V)E+\sigma G/\sqrt L,\qquad
 G\sim N(0,I),\quad m=\sqrt{Bh_f},\quad \sigma=\sqrt{1-k^2/V}.
\]
Here \(u\) is an independent uniform bias direction. In label order \(V=(49/410,1/6)_i\), \(k=(-79/820,-11/80)_i\sqrt{h_f}\), and \(h_f=(1640/447,640/149)_i\). These follow from the pair regression in supplement lines 1510–1515 and the design constants at lines 1503–1508. Both \(k\)'s are negative.

**Proved here.** Conditional on \(Y\) and the Gram of \(E,Y\), rotational invariance makes \(P_{Y^\perp}E\) uniform on its sphere. For any offset based on \(Y\) and independent randomization, its inner product with that perpendicular vector is nonnegative with probability at least \(1/2\). A wide report fails on the nominal orbit. Every rule therefore has joint failure at cap \(\sqrt W\) at least
\[
 \tfrac12\Pr\{\|P_{Y^\perp}E\|^2>W\}.
\]

**Proved here.** Set \(R=\|E\|\), \(t=u^\top E/R\). Use \(E/R\) and the normalized part of \(u\) orthogonal to \(E\) as the first two axes. Independently \(R^2=V\chi_d^2/L\), \(t\) has density \(c_d(1-t^2)^{(d-3)/2}\) with \(c_d=\Gamma(d/2)/[\sqrt\pi\Gamma((d-1)/2)]\), and the first two coordinates \(G_1,G_2\) are independent standard normals. Fix \(q>1,\ 0\le a<b<1,\ d=L\). Impose
\[
 \chi_d^2\in[dq,dq+3],\quad t\in[a,b],\quad 0\le G_1\le1,\quad G_2\ge0.
\]
Take
\[
 p=\max\{|ma+(k/V)\sqrt{V(q+3/d)}|,\ |mb+(k/V)\sqrt{Vq}+\sigma/\sqrt d|\}.
\]
The component of \(Y\) parallel to \(E\) has absolute value at most \(p\), and its squared perpendicular norm is at least \(m^2(1-b^2)\). Hence
\[
 \|P_{Y^\perp}E\|^2 \ge \frac{Vq\,m^2(1-b^2)}{m^2(1-b^2)+p^2}.
\]
For every width strictly below that value the reflection bound implies
\[
 \Pr(\text{joint failure})\ \ge\
 3 f_{\chi^2_d}(dq+3)\,(b-a)c_d(1-b^2)^{(d-3)/2}
 [\Phi(1)-1/2]/4 .
\]
Both interval densities decrease over the chosen intervals. The right-hand side bounds the point-prior failure in the variational criterion lb:finite.

**Computed in floating point.** The program revealed_lower.py takes \(b=a+1/(\sqrt d+da)\), selects \(q\) by setting the log probability lower bound to \(-L+0.03\), and adjusts \(a\) to improve the bound. Every allowed \(a\) yields a certificate. A separate 50-decimal evaluation checks \(|\log P_{\rm bound}+L-0.03|<10^{-7}\) and reproduces every width within \(10^{-12}\) at the squared length returned by the contact solver. The reported width uses a further subtraction of \(10^{-9}\). The file revealed_lower.csv retains \(a,b,q,B\) for every row. The root solver in finite.py checks positive normal weights and residual below \(10^{-10}\) at the requested \(z\). Whether this conservative event bound has the exact revealed limit is not established.

## A two-point prior on the same face

**Proved here.** Write \(X=E/\sqrt V,\ p=k/\sqrt V,\ \sigma^2=1-p^2\) and \(R=(Y-pX)/\sigma\). At a true-face squared length \(B'\), \(X\) is a central Gaussian independent of \(R\), whose scaled squared mean length is \(B'h_f/\sigma^2\). The scalars \(Q=X^\top R/\|R\|,\ U=\|P_{R^\perp}X\|^2,\ S=\|R\|^2\) are independent with laws \(N(0,1/L),\ \chi^2_{d-1}/L,\ \chi_d^2(LB'h_f/\sigma^2)/L\). The observed \(y=\|Y\|^2\) satisfies \(y=p^2U+(pQ+\sigma\sqrt S)^2\). On the positive square-root branch,
\[
 S=(\sqrt{y-p^2U}-pQ)^2/\sigma^2,\qquad
 \|P_{Y^\perp}E\|^2=VU\sigma^2 S/y .
\]
For \(Q\ge0,\ p<0\), \(dS/dy\ge1/\sigma^2\). By rotation the probability of a small report given these scalars depends only on \(y\). Conditional on the Gram and a small report the same reflection inequality gives miss probability at least \(1/2\) whenever \(VU\sigma^2 S/y>W\).

**Proved here.** Give equal prior masses to the nominal length \(B\) and another true-face length \(B'\) with no cap. Let \(f_N\) be the nominal density of \(y\). For any rectangle of \(y,Q,U\) where the displayed loss exceeds \(W\), the prior Bayes failure is bounded below by
\[
 \int_{\text{box in }y}
 \min\left\{\frac{f_N(y)}2,\ \frac14
 \int_{\text{box in }Q,U} f_Q(Q) f_U(U) f_{S,B'}(S)\frac{dS}{dy}\,dQ\,dU \right\}dy .
\]
This follows by charging wide reports to the nominal state and small misses to the second state; independent ancillary randomization is allowed. The script revealed_two.py implements uniform lower bounds on these densities over boxes. For each noncentral squared norm density it uses the central chi-square density times the exact spherical likelihood in supplement lb:radial (lines 1261–1267). Restrict the angular integral to the specified positive interval; at fixed angle the log integrand is concave in the squared norm, and at fixed squared norm it is concave in the angle. Its minimum over the rectangle therefore occurs at a corner. The central chi-square and positive Gaussian interval densities attain their minima at the upper endpoints here. The data file records the two actual physical lengths \(B,B'\), and lower endpoints of the \(y,Q,U\) intervals. The intervals have lengths \(6/L,\ 1/(\sqrt L+LQ_{\rm lo}),\ 3/L\).

**Computed in floating point.** For each row in revealed_two.csv the log lower bound on failure exceeds \(-L\) by \(0.04\) to \(10^{-6}\) in two independent evaluations (binary64 arithmetic and 55-decimal mpmath). The width includes a \(10^{-9}\) downward guard. At \(L=327680,z=1.28\), the resulting lower bounds exceed \(0.53571719,0.74446611\).

## The limiting revealed height at the contact

**Proved here for the worked design.** The profile rate for \(Q,U,S\) is \(Q^2/2+\phi_1(U)+\phi_1(S){\bf1}_{S<1}\), by the independent laws above and minimization over the competing mean length. The nominal scalar observation cost is the one-dimensional noncentral rate of \(y\) with squared mean \(Bh_f\). Write \(y_+\) for its upper unit-cost root and \(q_+\) for the upper root \(\phi_1(q_+)=1\). By the known revealed program (supplement lines 1024–1028 and 1510–1528), the maximized loss is
\[
 F=\max_{1\le U\le q_+} V U
 \left[\sqrt{1-\frac{p^2 U}{y_+}}-\frac{p\sqrt{3-U+\log U}}{\sqrt{y_+}}\right]^2 .
\]
Here \(y_+>10\) because the nominal typical value \(1+Bh_f>10\) by the certified contact enclosures (lines 1299–1305). For proof, cost at most one implies \(Q^2\le3-U+\log U\). For \(U\le1\) the loss is at most \(V(U+Q^2)\le3V\), which is beaten on the range \(U>1\) (in this design \(Q=0,U=q_+,y=y_+\) suffices). For \(U\ge1\), upper bound the span-projected error by choosing the positive square-root branch and \(Q=\sqrt{3-U+\log U}\), which maximizes the squared numerator at fixed \(y,U\). Write \(\sin\theta=|p|\sqrt{U/y}\); the expression becomes \(V(\sqrt U\cos\theta+Q\sin\theta)^2\). Its unconstrained maximum on all \(y\ge p^2U\) occurs at \(y_{\rm opt}=p^2 U(U+Q^2)/Q^2\) with value \(V(U+Q^2)\). Below \(y_{\rm opt}\) it increases with \(y\), so if \(y_{\rm opt}\ge y_+\) its value anywhere feasible is bounded by the upper endpoint. If \(y_{\rm opt}<y_+\), increase \(U\) toward \(q_+\) until \(y_{\rm opt}=y_+\), possible by continuity and \(Q\to0\). The corresponding value \(V(3+\log U)\) can only increase. Hence the overall upper bound occurs at \(y_+\). Every displayed candidate at \(y_+\) is feasible since \(Q\ge0,\ p<0,\ q_+<5,\ y_+>10\) give positive-branch \(S>1\), so its profiled length cost vanishes.

**Computed in floating point.** At the respective contacts \(y_+\simeq56.560634413\) on both labels. Maximizing in \(U\) gives \(U\simeq4.42649409,4.37157260\), and \(F\simeq0.53574260750,0.74450162190\). These are binary64 evaluations by SciPy Brent root finding and bounded scalar minimization. The contact problem and the original single-face program give separate checks in the main report.

## A finite affine rule

**Proved here.** Use the competing-label classifier of finite.py. Let \(r<1\) bound its nominal rejection probability divided by \(\delta\), and assume its probability of accepting on the competing face is at most \(\delta\). Return the full space unless it accepts and \(y\le h\). On acceptance return the ball centered at the trusted-pair estimate plus \(aY\), with the fixed squared cap \(W\). Define \(K=1+\log[2/(1-r)]/L\). Choose the upper scalar root \(N_{\rm nom}(h,Bh_f)\ge K\), so the exact normal quadratic-moment Chernoff inequality bounds nominal gate rejection by \(\delta(1-r)/2\).

**Proved here.** At every length on the true face, tilt by \(t\|E+aY\|^2-\lambda\|Y\|^2\) multiplied by \(L\), with \(u=1-2Vt>0,\ \lambda=ta^2/u,\ a>0,\ t>0\). With \(\Sigma=\left(\begin{smallmatrix}V&k\\k&1\end{smallmatrix}\right)\) and \(A=t(1,a)^\top(1,a)-\operatorname{diag}(0,\lambda)\), the mean-dependent cumulant term has numerator \(A_{22}-2V\det A=ta^2-\lambda+2Vt\lambda=0\). The determinant of \(I-2\Sigma A\) is \((u-2kta)^2/u\), and the Gaussian moment exists: the determinant remains positive as \(a\) varies from zero because \(k<0\); at zero the moment is interior. Thus a valid cap is
\[
 W=\frac{a^2 h}{u}+\frac{K-\log((u-2kta)/\sqrt u)}{t}.
\]
Indeed the probability of a miss with \(y\le h\) is at most \(\delta(1-r)/2\), uniformly in all true-face lengths. This and the two nominal rejection bounds verify joint nominal and uniform coverage obligations by addition. At fixed \(t\), minimize the displayed cap over \(a\) using
\[
 a=\frac{-2ku}{h(u+\sqrt{u^2+8k^2tu/h})}.
\]
Any admissible \(t\) and the corresponding reported \(a\) certify the bound.

**Computed in floating point.** The program revealed_upper.py includes \(10^{-5}\) slack in the upper bound on \(\log r\) from finite.py, raises the nominal gate by \(10^{-10}\), and raises the reported affine squared cap by \(10^{-9}\). It recomputes the two quadratic-rate exponents with 55-decimal arithmetic and checks that the sum of the three stated upper risk bounds is below \(\delta\). The explicit parameters and the residual log margin appear in revealed_upper.csv.

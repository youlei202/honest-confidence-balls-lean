# Quantitative reference-sphere bound for the capped rule

**Proved here.** Write $q=c^2$, $p=25$, $a=17.66$, and $F=P(\chi^2_p\le q)$. The arguments below apply to both exact quantiles $F=.95,.9501$. Let $H(\rho)$ denote conditional coverage of the all-positive-part reference rule at $\rho=\|\theta-Y\|$. The event that the switched rule loses coverage has probability at most the gate probability $G(s)$.

**Taken from a source.** Hwang and Casella's August 1981 manuscript, Theorem 2.1 (p. 7) and proof of Theorem 3.1 (pp. 15–18), give $H\ge F$ and that $H$ is decreasing for $\rho>c$ under their root condition. Their proof on p. 16 uses “expression (2.21) is negative for all” $\|\theta\|>c$. **Computed with outward rounding.** The interval tests in `tables.log` verify the root condition at both quantiles.

**Proved here — explicit large-mean bound.** For $\rho>c$, the covered target ball $u=\mu+z,\ \|z\|\le c$, in the space of the *shrunken observation* excludes the origin. There is no contribution from the positive-part atom. The inverse of the radial shrinkage map is $w=(1+t)u$, where $t(1+t)=a/\|u\|^2$. Write $h=1/\rho$, choose the first axis along $\mu$, and set $B=1+2hz_1+h^2\|z\|^2$. The Jacobian is $(1+t)^p/(1+2t)$, by the tangential and radial eigenvalues. Relative to standard normal density $\phi_p(z)$, the inverse-image integrand is
$$
 J(h,z)=\frac{(1+t)^p}{1+2t}
 \exp\!\left[-t(z_1/h+\|z\|^2)-\frac{t^2 B}{2h^2}\right],
 \qquad t=\frac{2ah^2}{B(1+\sqrt{1+4ah^2/B})}.
$$
Integrating $J\phi_p$ on the fixed ball gives $H(1/h)$ for small positive real $h$.

**Proved here — coefficients.** At $h=0$ the singularities are removable. The coefficient of $h$ is $-az_1$. The coefficient of $h^2$ in $J$ is
$$
 a(p-2)-a(\|z\|^2-2z_1^2)-a^2/2+a^2z_1^2/2 .
$$
Indeed $t=ah^2-2az_1h^3+O(h^4)$. By symmetry the integrated function is even under $h\mapsto-h$, and $\int\|z\|^2\phi_p=p\int z_1^2\phi_p$ on the ball. Thus the second coefficient is
$$
 K=a(p-2-a/2)\,[P(k,x)-P(k+1,x)]
   =a(p-2-a/2)e^{-x}x^k/\Gamma(k+1),\quad k=p/2,\ x=q/2 .
$$
Here the integral of $z_1^2\phi_p$ is the probability for $p+2$ degrees of freedom, by radial integration.

**Computed with outward rounding.** `capped.py` verifies $K>7$ over the entire enclosure $37.652484\le q\le37.66148$. Its outward endpoints are in `capped.log`.

**Proved here — remainder.** For complex $|h|\le1/100$ and real $\|z\|\le c<7$, $|B-1|<.15$, $|4ah^2/B|<.009$, and the principal square root has positive real part. Hence $|t|\le43|h|^2$. The modulus of the exponent in $J$ is at most $43(.01\cdot7+.0001\cdot49)+43^2(1.15)(.0001)/2<3.34$. The prefactor is bounded by $(1.0043)^{25}/(1-.0086)<1.14$, so $|J|<64$. These strict bounds give analyticity on a neighborhood of the closed disk and justify integration of the series. Cauchy's coefficient estimate, the integrated bound 64, and evenness give
$$
 |H(\rho)-F-K/\rho^2|\le
 64(100/\rho)^4/[1-(100/\rho)^2]\quad(\rho>100).
$$
At $M=100000$ and beyond the right side is less than $1/\rho^2$. In particular $H(\rho)\ge F+3/\rho^2$ there. Monotonicity on $c<\rho\le M$ extends this to $H(\rho)\ge F+3/\max(M,\rho)^2$ for every $\rho>c$.

**Computed with outward rounding.** At the single mean norm $\rho_0=44/\sqrt2>30$, `capped.py` gives $H(\rho_0)\ge0.9567660062$ even for $q=37.652484$. With the independent $Z,R$ of the compact certificate, $\sqrt{2}W=(44+Z,R\omega)$. Over each axial cell and a whole radial strip $0\le R\le r$, enclose $g=35.32/((44+Z)^2+R^2)$ by exact fractions. Accept a strip only if the upper bound on $(Z-g(44+Z))^2+(1-g)^2R^2$ is at most $2q$. On these cells $g<1$. Sum the same downward marginal masses as the compact certificate. Every strip counted is explicitly checked.

**Proved here — unconditional excess and gate.** Write $E=Y-\theta-b\sim N(0,I_p)$. On $\{E_1\ge0,\ \|E\|\le8\}$ one has $s\le\rho\le s+8$. By reflection and Markov's inequality its probability is at least $(1-25/64)/2>.30$. All remaining conditional means contribute nonnegative excess.

- For $11.74\le s\le22$, the event puts $c<\rho\le30<\rho_0$. The averaged reference excess is at least $.30(.9567660062-F)>.0001\ge G(s)$.
- For $s\ge22$, the averaged reference excess is at least $.9/\max(M,s+8)^2\ge .9/(s+100008)^2$. Projection of $Y-X\sim N(b,2I)$ onto $b/s$ gives $G(s)\le\exp[-(s-\sqrt{78})^2/4]\le\exp[-(s-9)^2/4]$ by the Gaussian Chernoff bound. Multiplying the latter by $(s+100008)^2$ gives a decreasing function on this range by logarithmic differentiation. At 22 its value is at most $100030^2\,2^{-42}<.9$.

**Proved here — conclusion.** Subtracting the gate still leaves strictly more than $F$ in both tail ranges. The compact certificate exceeds both $F$'s. Thus the exact capped rule is honest at .95, and the .9501 version actually exceeds .9501 at each finite $s$. As $s\to\infty$, $\|Y-X\|\to\infty$ in probability, the gate probability vanishes and the large centre's displacement from $X$ has norm $a/\|Y-X\|\to0$ in probability. Since the trusted squared norm has a continuous law, coverage tends to $F$. The literal squared radius 37.652484 has $F<.95$ by `tables.log`. It therefore falls below .95 for all sufficiently large $s$.

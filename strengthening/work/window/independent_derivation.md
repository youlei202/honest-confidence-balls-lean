# Independent derivation: the sharp transition window
> **Status (note added for this repository).** This is the second of two derivations of the window threshold, made independently of `derivation/REPORT.md` and by a different route. It was given the model and the known theory of Appendix A together with the unverified conjecture of Appendix A.6, but not the first derivation or its constant. Notation: its K, z_* and V_i are C*, z_c and M_i of `README.md`. Its own status labels are kept: the confidence-ball transfer and the global localization are proof sketches, and the independent line-by-line review (`review/AUDIT.md`) finds the transfer sketch incomplete (it treats bounded centres only). The code of its interval certificate and of its finite-L checks (Section 4) is not part of this repository and was not run here, so the enclosure (4.8) is not verified here; of the finite-L table only the row at z_* was reproduced independently (`review/AUDIT.md`, Section 4.2). The references of Section 7 have not been checked against their primary sources. The closed left values 1.95153 and 2.02179 quoted in Section 2 and Appendix A.2 come from the manuscript's table and are low in the fifth decimal (recomputed: 1.95155 and 2.02182; `comparison.md`). It is not a finished proof.
## Scope and principal conclusion

The model, the notation and the known first-order theory are those of the manuscript, restated in Appendix A (A.1–A.3). The conjecture of Appendix A.6 is not assumed. All radii below are in the scaled experiment, so their squares are the quantities denoted by W in Appendix A.1.

For the worked design, write F_i for the revealed value at contact and V_i for the closed left value. The regular-contact calculation gives

\[
z_* = 1.296080216393042932851155117913\ldots
\]

for both labels. The sharp strict-side conclusion is

\[
z_n\to z<z_*\Longrightarrow W_{i,n}(B_n)\to F_i,
\qquad
z_n\to z>z_*\Longrightarrow W_{i,n}(B_n)\to V_i.
\tag{0.1}
\]

At equality, **the assumption z_n→z_* does not determine a limit**. Every height in [F_i,V_i] can occur along sequences approaching this same critical z, and sequences without a limiting height can also be constructed. Thus the appropriate limiting graph has a vertical interval at z_*, rather than an assigned value there. This refutes literal H1 (Appendix A.6). It does not give a continuous interpolation over an interval of z.

The proof is organized below. The finite-sample criterion, continuity obstruction, exact density constants and local minimax problem are derived explicitly. The confidence-ball transfer and global Laplace localization are given as proof sketches, with the uniform bounds they require identified and justified from the Gaussian densities. The decimal certificate is an outward-rounded interval calculation. Finite-L quadrature checks are exploratory, not certified coverage bounds. The particular path z_n≡z_* and the size of its finer transition layer remain unresolved here.

The strict-side confidence theorem is stated for a regular interior contact satisfying the active-nuisance and localization conditions in Sections 3–4. The worked design satisfies them. I do not assert the same closed formula for a contact at competing length zero or another degenerate contact.

## 1. The finite-sample criterion

### Proposition 1.1 — Correctness at the level of minimax infima

For d≥4, Γ positive definite, randomized procedures allowed, and prescribed caps w_ell, the formula of Appendix A.4 is correct as a minimax value:

\[
\inf_C\sup_{\theta,\ell,u}
P_{\theta,\ell,u}\{\theta\notin C\text{ or }\operatorname{rad}(C)>w_\ell\}
=1-\inf_{\pi\text{ finite}}S(\pi,w).
\tag{1.1}
\]

For uncapped states the radius condition is absent. The first term inside the maximum in S represents a full-space report. If only finite balls are permitted, that term is a supremum attained in the closure. It does not change the minimax infimum or the infimum radius obtained by inverting a single cap at δ.

**Proof.** Let A be the scaled all-study GLS estimate. Conditional on the state and its uniform bias direction U,

\[
A-\theta'=\alpha_f\sqrt B\,U+\varepsilon,
\qquad \varepsilon\sim N_d(0,sI/L),
\]

with ε independent of the whitened differences. Integrating U gives exactly the likelihood ratio f_ell of Appendix A.4. Conditional on Z, the posterior distribution of U is the stated spherical tilt. The normalization of its three-coordinate marginal is

\[
\frac{\Gamma(d/2)}{\pi^{3/2}\Gamma((d-3)/2)}
(1-\|\zeta\|^2)^{(d-5)/2}1_{\{\|\zeta\|<1\}}.
\]

Every rotationally invariant randomized relative centre is represented by Qx+lV, where Q=ZH^{-1/2} and V is a uniformly randomized unit vector perpendicular to its two columns. This produces the noncentral-chi-square coverage formula p_ell, including its plus sign in the cross term.

For a finite prior, a finite reporting radius can be increased to the next finite cap without losing any eligible success. An infinite-radius report succeeds precisely in the uncapped states. Pointwise optimization therefore gives S.

For the lower bound against arbitrary procedures, put a uniform prior on θ′ in a box [-T,T]^d, independently of the finite state prior and U. In the limit T→∞, translating the box by the integrable GLS error changes its distribution in total variation by o(1). Thus A becomes an uninformative location coordinate and the preceding conditional Bayes bound applies. This avoids assuming an invariant minimizer exists.

For the reverse inequality, compactify the randomized action space by full-space and zero-success actions. Joint laws of H and actions with fixed H marginal are tight and compact; state success is upper semicontinuous in the action. Likelihood-ratio tails are integrable independently of the decision rule. A compact-convex minimax argument gives equality with the infimum over finitely supported priors. The resulting invariant kernels are implementable by Qx+lV.

Finally replace a full-space report by a trusted-X_0 ball with failure at most ε. This increases every coverage risk by at most ε uniformly. Let ε decrease to zero. For inversion at an exact risk level, first enlarge the finite cap slightly to create positive nominal slack, then mix a small probability of a more conservative trusted ball to restore exact honesty. Section 2 supplies a quantitative version. ∎

**Qualification.** Equation (1.1) is a value identity. It does not claim that a finite prior, a finite centre, or a finite fallback radius attains every infimum. No attainment is needed for the radius definition in the question.

## 2. H1 and the shape of the limit

### Proposition 2.1 — Finite-sample continuity

For fixed finite d,L and B>0, the optimal scaled radius r_L(B), and hence W_L(B)=r_L(B)^2, is continuous in B.

**Proof.** Let m_L(B,t) be the minimax maximum of the honesty risks over all allowed states and the nominal capped joint risk at (i,B), with cap t. In the compactified problem an action is a radius-t ball or a wide report. All smaller balls can be inflated to t.

Only the nominal capped constraint changes with B. Gaussian total variation gives

\[
|m_L(B,t)-m_L(B',t)|
\le 2\Phi\!\left(\frac{\sqrt{L(\Gamma^{-1})_{ff}}|\sqrt B-\sqrt{B'}|}{2}\right)-1.
\tag{2.1}
\]

For continuity in t, every conditional target distribution is a mixture of Gaussians with covariance sI/L. Its density is uniformly at most (L/(2πs))^{d/2}; the mass of the shell between radii t and t′ is therefore bounded by this constant times the shell volume, uniformly over H, state and centre.

There is also strict decrease in the cap. If 0<t<t′, put

\[
k=\frac{F_{\chi_d^2}(Lt'^2/s)}{F_{\chi_d^2}(Lt^2/s)}>1.
\]

The noncentral radial density divided by the central radial density is an increasing function of radius. Therefore every noncentral Gaussian ball probability, and every mixture p_ell, satisfies p_ell(t′)≥k p_ell(t). If a rule has maximum failure v, inflate its small balls and mix in a full-space report with probability

\[
\gamma=1-\frac1{v+k(1-v)}.
\]

Both its honesty risk and its nominal joint risk become at most

\[
\frac{v}{v+k(1-v)}<v.
\tag{2.2}
\]

The inequality also holds for infima and, by trusted fallback approximation, for finite-ball infima. Thus m_L(B,t) crosses δ strictly and continuously, and its inverse r_L(B) is continuous. ∎

### Corollary 2.2 — Literal H1 is false without any sharp testing calculation

For every h strictly between F_i and V_i, there exists a sequence with B_n→B_i^*, a finite limiting z, and W_{i,n}(B_n)→h.

**Proof.** Pick nearby endpoints whose z-coordinates are ±K_L, with K_L→∞ sufficiently slowly, for example sqrt(log L). Both biases converge to contact. By the outer-window theorem (Appendix A.3), their widths converge to F_i and V_i. Continuity gives an intermediate bias with W_L=h. Its z values must be bounded: an unbounded subsequence would have a further subsequence tending to +∞ or −∞, contradicting those outer limits. Extract a finite-z subsequence. ∎

This argument does not imply a continuous interpolation in z. The intermediate heights may all accumulate at one value of z.

### Theorem 2.3 — Strict sides and the critical interval, for the worked design

Let z_* be the constant computed in Section 4. Then (0.1) holds. Moreover, for each h∈[F_i,V_i], there are sequences with z_n→z_* and W_{i,n}(B_n)→h. Consequently z_n→z_* alone gives no sequence-independent answer.

The endpoint values, taken from the manuscript's table (Appendix A.2), are as follows. The closed left values there are low in the fifth decimal (recomputed: 1.95155 and 2.02182, see `comparison.md`); this does not affect the threshold.

| Label | F_i | V_i |
|---|---:|---:|
| 1 | 0.53574 | 1.95153 |
| 2 | 0.74450 | 2.02179 |

**Proof sketch of the confidence-ball transfer.** At contact put K_i=F_{1,i}(H_*). The competing feasible set consists of one lift S_f^*. Its diagnostic cost is already one, and the conditional cost has a unique zero. The geometric minimax identity is

\[
V_i=\inf_{\mathbf1^Ta=1}\max\left\{
\sup_{S\in K_i}a^TSa,\ a^TS_f^*a\right\}.
\tag{2.3}
\]

It follows from g(S)=min_{1^Ta=1}a^TSa and convex minimax over the convex hull of K_i and S_f^*. The set K_i is convex and compact. The unbiased principal Gram bounds its size; the fixed diagnostic Gram bounds the other entries; singular limits have diverging rate. The competing diagnostic optimizing length is unique; at that fixed length the full-Gram rate is strictly convex in S, so its constrained conditional minimizer is unique. This proves the singleton assertion above. Since N_B(H_*,B_i^*)>0, reducing the nominal length strictly decreases its diagnostic cost. Thus J_i(H_*)<1 and K_i has a strictly feasible lift.

Fix a squared cap t²<V_i. Any bounded centre which can cover the competing typical lift must violate some true-label lift by a fixed amount. Mixing that lift slightly with an interior lift preserves a strict distance violation and makes its rate strictly less than one. Compactness of the relevant centre set gives finitely many witnesses S_i^(k), all of rate ≤1−η, for a common η>0. A perpendicular centre offset contributes its squared length to every limiting squared distance and cannot remove this obstruction.

Here is the uniform probability estimate behind this argument. For a full 3×3 Gram S under a fixed bias length b,

\[
p_{j,b}^{S}(S)=p_0^S(S)e^{-Lb h_3/2}
\psi_d(L\sqrt{b z_3(S)}),
\quad h_3=e_f^T\Gamma^{-1}e_f,
\quad z_3=e_f^T\Gamma^{-1}S\Gamma^{-1}e_f.
\tag{2.4}
\]

Its density is a positive continuous prefactor times L³ exp(−L N^{(3)}(S,b)), uniformly on compact positive-definite sets. Minimizing in b gives the specified joint free-mean rate I; the minimizing length is (z_3−v h_3)_+/h_3². This can also be checked directly in the definition of I: whiten Γ, let e be the unit free-mean direction, and shrink S only in its S e direction until e^TTe=v, if e^TSe>v. The resulting reduction from W(S) is [e^TSe−v−v log(e^TSe/v)]/2.

Choose a small full-Gram neighbourhood of each witness, staying below rate 1−η/2. On any fixed compact local diagnostic box, honest failure at a witness is therefore exponentially more expensive than competing diagnostic mass. More explicitly, the full-Gram lower density is at least c L³ exp[−(1−η/2)L], whereas the competing diagnostic density there is at most C L²δ. Integrating over the action incidence set shows that honesty forces the competing mass of witness-violating actions to be o(δ).

For every remaining capped action the competing typical squared distance exceeds t² by a fixed margin. Conditional Gaussian concentration and spherical projection concentration make its miss probability 1−o(1), uniformly over bounded centres. The exact statement is the integrated one

\[
\int_{\mathcal B_L}q_{\rm cap}(H)[1-p_f(t,\text{centre},H)]\,dP_f^H
=\int_{\mathcal B_L}q_{\rm cap}(H)\,dP_f^H+o(\delta).
\tag{2.5}
\]

Uniformity over a compact set of local competing lengths follows from the same formulas. A finite approximation to the least-favourable Gaussian length mixture, followed by expanding the compact set, yields the full local testing lower bound.

Under the nominal state, the probability of a wide report is at most δ. Under each competing state, (2.5) makes narrow reports in the contact region cost their full probability to first order. Section 4's local minimax testing value is e^z K. If z>−log K, a fixed cap below V_i is impossible.

For z<−log K, the exact conditional test of Section 4 has both relevant errors strictly below δ after choosing its competing level qδ with q<1 sufficiently close to one. On accepting the nominal label use a revealed-label ball with error δ/L²; otherwise use a wide trusted ball with error δ/L². For any fixed cap above sqrt(F_i), the revealed ball attains that cap with joint failure o(δ), by the known revealed theory (Appendix A.2) applied at L+2 log L. This proves the upper bound F_i; the revealed lower bound supplies the reverse inequality.

A generic two-label inversion at cost cutoff 1+ε_L, with ε_L→0 and L ε_L≫log L, gives limsup W≤V_i for all sequences approaching contact. Its coverage failure and nominal diagnostic-tail failure are o(δ); continuity of the compact Gram program bounds its radius by V_i+o(1). The revealed lower bound gives liminf W≥F_i. Thus the bounds at critical z are exactly this interval.

Finally apply the continuity construction with any h∈(F_i,V_i). The strict-side conclusions force its bounded z values to converge to z_*. Endpoint sequences follow by diagonal selection. Alternating two such sequences gives nonconvergence at z_*. ∎

**Proof-sketch scope.** The uniform bounds used above follow from (2.4), compact Laplace expansions and Gaussian/spherical concentration. Explicit finite-L constants for those bounds have not been tabulated. No assertion about a canonical equality path, such as z_n identically z_*, follows from this proof.

## 3. Local experiment and exact constants

### 3.1 Full diagnostic Gram density

Use the unwhitened H of Appendix A.2, and Lebesgue measure dH11 dH12 dH22. Put v=d/L exactly and, for the biased index f,

\[
h_f=e_f^TC^{-1}e_f,\quad Z_f=e_f^TC^{-1}HC^{-1}e_f,
\quad q=\sqrt{v^2+4B Z_f},\quad m=\frac{2\sqrt{B Z_f}}{v+q}.
\]

Then, uniformly on compact positive-definite H sets and compact B sets,

\[
p_{i,B}^H(H)=L^{3/2}\kappa_{i,B}(H;v)e^{-L N_{v,i}(H,B)}[1+O(L^{-1})],
\]

\[
\boxed{\kappa_{i,B}(H;v)=
\frac{v^{3/2}}{2^{5/2}\pi^{3/2}|H|^{3/2}\sqrt{1-m^4}}.}
\tag{3.1}
\]

**Derivation.** The central Wishart density is

\[
\frac{L^d|H|^{(d-3)/2}e^{-L\operatorname{tr}(C^{-1}H)/2}}
{2^d\Gamma_2(d/2)|C|^{d/2}},
\quad\Gamma_2(a)=\sqrt\pi\Gamma(a)\Gamma(a-1/2).
\]

Stirling leaves the prefactor L^{3/2}v^{3/2}/[2^{5/2}π^{3/2}|H|^{3/2}]. The noncentral likelihood multiplier is the exact spherical integral. Its saddle m solves x=vm/(1−m²), x=sqrt(BZ_f). Retaining both the sphere normalization and its Laplace Hessian gives

\[
\psi_d(Lx)=\frac{e^{L A_v(x)}}{\sqrt{1-m^4}}[1+O(L^{-1})],
\]

\[
A_v(\sqrt{B Z_f})=\frac{q-v}{2}+\frac v2\log\frac{2v}{v+q},
\qquad \frac1{\sqrt{1-m^4}}=\frac{v+q}{2\sqrt{vq}}.
\tag{3.2}
\]

These constants use the stated three-entry measure. Switching to Frobenius-orthonormal matrix coordinates without changing the volume factor would change a constant.

### 3.2 Derivatives and the straight local chart

For the noncentral contribution viewed as a function of (Z_f,B),

\[
N_Z=-\frac B{v+q},\quad
N_{ZZ}=\frac{2B^2}{q(v+q)^2},\quad
N_B=\frac{h_f}{2}-\frac{Z_f}{v+q},
\]

\[
N_{BB}=\frac{2Z_f^2}{q(v+q)^2},\qquad
N_{ZB}=-\frac1{2q}.
\tag{3.3}
\]

For symmetric perturbations E,F,

\[
d\mathcal W[E]=\tfrac12\operatorname{tr}[(C^{-1}-vH^{-1})E],
\quad
d^2\mathcal W[E,F]=\tfrac v2\operatorname{tr}(H^{-1}EH^{-1}F).
\]

Add N_Z dZ to the gradient, N_ZZ dZ⊗dZ to the Hessian, and N_ZB dZ for the mixed derivative. For an interior competing minimizing length,

\[
J_{HH}=Q_{HH}-Q_{Hb}Q_{bH}/Q_{bb},
\tag{3.4}
\]

where Q(H,b)=N_{v,f}(H,b). This Schur complement does not permit replacing the fixed-length family by pointwise profiling in a sharp testing calculation.

Let x=(H11,H12,H22), choose n along the nominal gradient, and let E be an orthonormal tangent basis. At the contact write

\[
\nabla N=a n,\quad\nabla Q=-b n,\quad a,b>0,\quad w=a/b.
\]

In x=x_B+n u/L+E t/sqrt(L), b_comp=b_B+η/sqrt(L), the measures divided by δ converge on compact sets to

\[
e^z\kappa_0 e^{-a u-t^TQ_0t/2}\,du\,dt,
\]

\[
e^z\kappa_1 e^{b u-t^TQ_1t/2-\eta c^Tt-h\eta^2/2}\,du\,dt,
\tag{3.5}
\]

with Q0=E^TN_HH E, Q1=E^TQ_HH E, c=E^TQ_Hb and h=Q_bb. The moving point H_B must be used. The Jacobian contributes L^{-2}, which combines with L^{3/2} and e^{-ρL} to give δe^z.

These are locally finite measures, not probability distributions. Their relevant opposite-tail error integrals are finite.

### 3.3 A simpler exact two-statistic reduction

Let Δ_j=sqrt(n/L)(X_j−X_0), and define

\[
s_c=C_{ii}-C_{if}^2/C_{ff},\quad
V=\Delta_f/\sqrt{C_{ff}},\quad
W=(\Delta_i-C_{if}\Delta_f/C_{ff})/\sqrt{s_c},
\]

\[
\lambda=-C_{if}/\sqrt{\det C},\quad \gamma=\lambda^2,\quad \beta=B/C_{ff}.
\]

Under the competitor V is central N(0,I/L), independently of W with arbitrary mean. Under the nominal spherical orbit, the means are sqrt(β)u and λsqrt(β)u. Put R=||W||², T=||V+λW||². Their exact nominal density is

\[
p_N(R,T)=p_{\chi_d^2/L}(R)\,
L f_{\chi_d^2(L\gamma R)}(LT)\,
e^{-L\beta(1+\gamma)/2}\psi_d(L\sqrt{\beta T}).
\tag{3.6}
\]

Define

\[
I_0(R)=\tfrac12[R-v-v\log(R/v)],
\]

\[
J(R,T)=\sup_{\vartheta<1/2}\left\{
\vartheta T+\tfrac v2\log(1-2\vartheta)
-\frac{\gamma R\vartheta}{1-2\vartheta}\right\},
\]

\[
N(R,T)=J(R,T)+I_0(R)+\frac{\beta(1+\gamma)}2-A_v(\sqrt{\beta T}).
\tag{3.7}
\]

For R>v the competing optimizing squared length is s_c(R−v), and the profiled rate is J. For R≤v it is J+I_0(R). The likelihood ratio between a nominal orbit and any fixed competing orbit depends only on (R,T); the remaining Gram coordinate has the same conditional saddle under both laws.

At contact let ϑ>0 be the saddle in J, y=1−2ϑ, and

\[
\mathcal V=2v/y^2+4\gamma R_*/y^3,\qquad
e=(1,\gamma/y)^T,\qquad q_\psi=\sqrt{v^2+4\beta T_*}.
\]

Then

\[
H_J=\mathcal V^{-1}(-\gamma/y^2,1)^T(-\gamma/y^2,1),
\]

\[
H_N=H_J+\operatorname{diag}\left(
\frac v{2R_*^2},\frac{2\beta^2}{q_\psi(v+q_\psi)^2}\right).
\]

Set

\[
G=e^T(H_N+wH_J)e,\quad V_N=1/G,\quad V_R=4R_*-2v,
\]

\[
D=\frac1{\vartheta\sqrt{2\pi\mathcal V}},\quad
\kappa_2=\frac{\sqrt v}{2\sqrt\pi R_*}
\frac1{\sqrt{2\pi\mathcal V}}
\frac{v+q_\psi}{2\sqrt{v q_\psi}},\quad
A=\frac{\kappa_2}{w\vartheta}\sqrt{\frac{2\pi}{G}}.
\tag{3.8}
\]

Let q_ρ(R) be the upper solution of J(R,q_ρ(R))=ρ. In the curved chart r=sqrt(L)(R−R_B), u=L[T−q_ρ(R)], the local experiment becomes

\[
d\mu_0=e^z A w\vartheta e^{w\vartheta u}\varphi_{V_N}(r)\,du\,dr,
\]

\[
d\mu_\eta=e^z D\vartheta e^{-\vartheta u}
\varphi_{V_R}(r-\eta/s_c)\,du\,dr.
\tag{3.9}
\]

The term wH_J in G is the curvature of the boundary J=ρ. Omitting it gives the wrong constant. Equations (3.1), (3.5) and (3.9) are equivalent descriptions before and after integrating the remaining Gram coordinate.

## 4. Solution, numerical values and certification

### Theorem 4.1 — Exact local minimax testing constant

The local testing problem is to choose a randomized region for rejecting the nominal state, with its nominal mass and the acceptance mass under every η each at most one. In (3.9), its minimax maximum error is e^z K.

If V_N≥V_R,

\[
\boxed{K=(A D^w)^{1/(1+w)},\qquad z_*=-\log K.}
\tag{4.1}
\]

If V_N<V_R, put x=V_N/V_R. Then

\[
\boxed{K=(A D^w)^{1/(1+w)}
\sqrt{\frac{1+w}{1+wx}}\,x^{w/[2(1+w)]}.}
\tag{4.2}
\]

**Proof.** In the first case mix η as N(0,s_c²(V_N−V_R)). Its convolution with the competing tangent distribution is exactly φ_VN. A Neyman–Pearson boundary u=c therefore has nominal error A exp(wϑc) and competing error D exp(−ϑc), the latter identical for every fixed η. Equalizing gives (4.1). The prior assigning nominal mass 1/(1+w) and competing mass w/(1+w), with that Gaussian length mixture, gives the matching Bayes lower bound. Truncated discrete approximations suffice if finite priors are required.

If V_N<V_R, the minimizing length η=0 is least favourable. The NP boundary is quadratic in r, with coefficient (1/V_N−1/V_R)/[2ϑ(1+w)]. Integrating the two Gaussian tangent factors gives (4.2). A shift η≠0 decreases the competing error, which verifies the saddle. ∎

### Exact global upper test in the active case

For α=qδ, accept the nominal label when

\[
LT\ge F^{-1}_{\chi_d^2(L\gamma R)}(1-\alpha).
\tag{4.3}
\]

Under every competing bias vector its conditional acceptance probability given W is exactly α. The conditional nominal likelihood ratio is

\[
e^{-L\beta/2}\,
\frac{\psi_d(L\sqrt{\beta T})}
{\psi_d(L\sqrt{\beta\gamma R})},
\]

so the ordering in (4.3) is conditional NP ordering.

The noncentral chi-square upper tail has the uniform compact expansion

\[
P\{\chi_d^2(L\gamma R)\ge LT\}
=L^{-1/2}D(R,T)e^{-LJ(R,T)}[1+O(L^{-1})].
\]

Its α=qδ quantile consequently satisfies

\[
J(R,T_{\alpha,L}(R))
=1-\frac{\log L}{2L}
+\frac{\log D(R,T_{\alpha,L}(R))-\log q}{L}+o(L^{-1}).
\tag{4.4}
\]

Substitution into (3.6), followed by a one-sided normal integration and a tangent Gaussian integration, gives

\[
P_N\{\text{reject nominal}\}
=\delta q^{-w}(K e^z)^{1+w}[1+o(1)].
\tag{4.5}
\]

For completeness, two global localization details matter. First, the profile J is valid without the extra R-marginal cost only for R>v. For the worked design,

\[
\inf_{R\le1}I_{N,R}(R)=10.116667172171\ldots>1,
\]

so this region is exponentially negligible. Second, the lower-T part of the rejection event can have J>1. There N_T=ϑ−β/(v+sqrt(v²+4βT))<0 whenever T≤v+γR, since ϑ≤0. Increasing T to the conditional central mean reduces N and gives J=0. Thus a rejection minimizer lies on the remaining portion where J≤1. The given unique contact is the unique dominant point. Coercivity excludes escaping or singular configurations, and compact sets away from it have a strict exponent gap. These facts justify the global use of (4.5).

For other designs the same argument gives a strict-side theorem under the displayed interior, active-nuisance and R≤v localization conditions. The inactive local problem is solved by (4.2); a globally matching construction for every possible covariance, and boundary competing-length cases, are not claimed in this report.

### Worked-design constants

Here C=[[1.025,0.975],[0.975,1.2]], γ=507/149, and both labels reduce to the same standardized experiment. The shared values are

\[
R_*=29.004574580753961607,\quad
T_*=129.860249525471461058,
\]

\[
\vartheta=0.062181528144602267109,\quad
w=0.997898766523581879765,
\]

\[
V_N=114.447623591265099476,\quad
V_R=114.018298323015846428,
\]

\[
A=0.283535135971076702,\quad
D=0.263997328410554374,
\]

\[
K=0.273602155112102897,\quad
\boxed{z_*=1.296080216393042933.}
\]

| Quantity | Label 1 | Label 2 |
|---|---:|---:|
| B_i^* | 9.918426618330944 | 8.471989403157681 |
| Competing minimizing squared length | 6.519815019581782 | 7.632954169266476 |
| ρ_B | 0.1040585908897544 | 0.1218246917733711 |
| 1/(2ρ_B) | 4.804985304190101 | 4.104258280662378 |
| Variance of least-favourable η | 0.02327014228614 | 0.03189435325833 |
| z_*/ρ_B | 12.45529278564019 | 10.63889592106767 |

The pure competitor at its optimizing length gives z=1.2960810992105 instead. It misses the true composite constant by about 8.83×10^{-7}. The small difference is real: V_N−V_R is strictly positive.

At d=L, the sharp boundary location is therefore

\[
B_{1,L}=B_1^*-
\frac{4.80498530419010\log L+12.45529278564019}{L}+o(L^{-1}),
\]

\[
B_{2,L}=B_2^*-
\frac{4.10425828066238\log L+10.63889592106767}{L}+o(L^{-1}).
\tag{4.6}
\]

These equations locate the critical boundary. An unspecified o(L^{-1}) remainder is not enough to assign the width on that boundary.

### Programme and interval certificate

The independent three-dimensional programme solves

\[
N(H,B)=1,\quad J(H)=1,\quad \nabla_HN+w\nabla_HJ=0
\]

and evaluates (3.1)–(3.5). A simpler one-dimensional certificate is available. At v=1 set y=1−2ϑ and

\[
R(\vartheta)=\frac{[1-\vartheta/y-\tfrac12\log y]y^2}{2\gamma\vartheta^2},
\quad T=1/y+\gamma R/y^2,
\]

\[
h=\frac{y(1-1/R)}{2\gamma},\quad
\beta=2h+4h^2T,\quad w=h/\vartheta-1,\quad q_\psi=1+4hT.
\]

Solve

\[
F(\vartheta)=I_0(R)+\frac{\beta(1+\gamma)}2
-\frac{q_\psi-1}{2}-\frac12\log\frac2{1+q_\psi}=0.
\tag{4.7}
\]

Using mpmath.iv at 70 decimal digits, I evaluated the endpoints

\[
\vartheta_-=0.0621815281446022671086007889243461,
\quad
\vartheta_+=0.0621815281446022671086007889243463.
\]

The outward-rounded intervals have F(ϑ_−)>7.92×10^{-33} and F(ϑ_+)<−7.81×10^{-33}. Interval propagation yields

\[
1.2960802163930429328511551179132565
<z_*<
1.2960802163930429328511551179133006.
\tag{4.8}
\]

It also certifies positive w, R_*>1, V_N−V_R>0.4293, positive ρ_B, and the R≤1 cost above 10.11. The contact identification uses the specified unique contact and the positive-multiplier KKT equations. J is convex, N is strictly convex in (R,T), and the R≤v correction is convex, so these equations establish the global diagnostic minimizer rather than just a stationary point. For the original contact maximization in B, the noncentral Gram cumulant is affine in B:

\[
\Lambda(\Theta;B)=-\tfrac v2\log\det(I-2C\Theta)
+B e_f^T\Theta(I-2C\Theta)^{-1}e_f.
\]

Its Legendre transform is jointly convex in (H,B). The positive nominal B derivative and multipliers 1/N_B, w/N_B therefore also certify the global constrained maximum of B. The code is an arithmetic certificate conditional on the documented mpmath interval implementation, not a proof-assistant certificate. (Note added for this repository: that code is not included here and the enclosure has not been re-run; z_* has been recomputed independently by other routes, not as an interval enclosure, in `checks/check_window_constants.log` and `review/AUDIT.md`, Section 4.2.)

### Finite-L checks of the test

Solving the moving contact equations so that z has the designated value, I integrated the exact density (3.6) below the exact conditional quantile. The competing test error is exactly δ. Nominal failure divided by δ was:

| z | L=50 | L=100 | L=200 | Limit from (4.5) |
|---|---:|---:|---:|---:|
| 0 | 0.0752376753 | 0.0754087159 | 0.0753653644 | 0.0750622833 |
| z_* | 1.0471592163 | 1.0266167731 | 1.0149057133 | 1 |
| 2 | 4.3132354947 | 4.2089913868 | 4.1513922295 | 4.0810751359 |

Increasing quadrature resolution and the integration range produced consistent results. These are numerical checks; no rigorous quadrature error bound or finite-L optimal-radius bracket is being claimed. (Note added for this repository: the code of these checks is not included here; the row at z_* was reproduced independently in `review/AUDIT.md`, Section 4.2; the rows at z = 0 and z = 2 were not.)

## 5. Budget and dimension details

### Conditional miss: one, or one half?

The relevant conclusion is (2.5), for honest rules at a fixed radius strictly below sqrt(V_i). It is not a pointwise assertion about every H or every rule. A ball whose boundary passes through the competing typical shell can indeed have conditional coverage near one half. At a fixed intermediate radius such a centre violates one of the strictly feasible same-label witnesses. Honesty confines those actions to an o(δ) competing-mass set. Thus one half cannot replace one in the leading testing budget for the strict-side theorem.

At the mixed radius the strict geometric gap disappears, and at the critical z the leading testing budget is exhausted. Boundary effects can matter there. The preceding argument deliberately assigns no universal value at equality.

### Failures elsewhere

For any fixed radius gap above sqrt(F_i), run the revealed procedure at error δ/L² and the trusted fallback at error δ/L². Their first-order scaled radii are unchanged because log(L²)=o(L). They consume o(δ), leaving asymptotically the whole nominal and competing budgets for the test. A fixed Bonferroni split would change the constant unnecessarily.

More generally, if testing is artificially limited to c_Nδ nominal error and c_Cδ competing error, the active-case feasibility condition becomes

\[
e^zK\le c_N^{1/(1+w)}c_C^{w/(1+w)}.
\]

The threshold shifts by [log c_N+w log c_C]/(1+w). This shows why budgeting matters at this scale.

### Bounded or slowly growing d−L

Exactly,

\[
N_v(H,B)=vN_1(H/v,B/v),\quad
J_v(H)=vJ_1(H/v),\quad
\rho_v(B)=v\rho_1(B/v).
\tag{5.1}
\]

At the worked-design contact,

\[
\rho_v^{\prime}=1-B_i^*\rho_B
=-0.03209749774695037\ldots
\]

for both labels, where the derivative is with respect to v, holding B fixed. If

\[
d=L+k+o(1),\qquad
B_L=B_i^*(1)-\beta_i\frac{\log L}{L}+\frac cL,
\]

then

\[
z_L\to-\rho_Bc-k\rho_v^{\prime}.
\tag{5.2}
\]

There is no additional multiplicative prefactor depending on bounded k when z is defined with the actual v=d/L. Its effect has already entered ρ_v. If k is bounded but oscillates, the exact-v definition still applies without requiring a limit for k.

For d−L=o(L), retain exact v and the moving saddle. The constants still converge to their v=1 values. Centering at v=1 without enough terms can miss contributions of order (d−L)²/L or (d−L)log L/L. A first-order dimension correction is not uniformly adequate.

## 6. Finite-L numerical brackets

### Lower bound: explicit finite priors

Let ell_0=(i,B_L) have cap t and all other prior states be uncapped. With W_k=π_k f_{ell_k}(H), compute Bayes failure directly:

\[
\mathcal B_\pi(t)=\int\min\left\{W_0,
\inf_{x\in\mathbb R^2,l\ge0}
\sum_kW_k[1-p_{\ell_k}(t,x,l,H)]\right\}\,dP_0^H.
\tag{6.1}
\]

Do not compute it as 1−S at exponentially small errors. A certified value exceeding δ rules out cap t.

An explicit two-state prior uses ell_0 and the competing state (f,b_B^*) with weights λ,1−λ; optimize λ on [0,1]. An explicit three-state choice adds (i,0), which is always valid though it can be weak. A more informative third state uses a strictly feasible witness S_i from Section 2 and its realizing length

\[
b_g=\frac{(z_3-vh_3)_+}{h_3^2},\quad
h_3=e_f^T\Gamma^{-1}e_f,\quad
z_3=e_f^T\Gamma^{-1}S_i\Gamma^{-1}e_f.
\tag{6.2}
\]

Optimize the three prior weights. A two-state prior need not enforce the extra same-label honesty constraints. A single witness need not control every centre. Neither two nor three support points are asserted to be asymptotically least favourable. To approach the sharp local lower constant, use several quadrature points for the Gaussian competing-length mixture and enough same-label witnesses.

### Upper bound: exact test plus explicit balls

Use (4.3) with ε_test=(1−1/L)δ. On nominal acceptance use a revealed-label ball with coverage/width error at most δ/L; on rejection use a trusted ball with error δ/L and radius above the proposed cap. If the nominal rejection probability is at most (1−1/L)δ, the cap is valid.

A completely explicit small ball is the pair-GLS ball using studies {0,i}. If

\[
\sigma_i^2=(\mathbf1^T\Gamma_{\{0,i\},\{0,i\}}^{-1}\mathbf1)^{-1},
\]

its scaled squared radius at error δ/L is

\[
t_{\rm pair}^2=\frac{\sigma_i^2}{L}\chi^2_{d,1-\delta/L}.
\]

The fallback has scaled squared radius Γ00 χ²_{d,1−δ/L}/L, enlarged if necessary to exceed the cap. Pair GLS is valid but may be above the revealed optimum of Appendix A.2. A tighter upper bracket uses the revealed-label version of the criterion of Appendix A.4 to construct the small ball.

The exact nominal testing error needs only two-dimensional quadrature. Let Z0∼N(0,1) and Q0∼χ²_{d−1} be independent, put m=sqrt(B/Cff),

\[
w_1=\lambda m+Z_0/\sqrt L,\quad
\nu=L\lambda^2(w_1^2+Q_0/L),\quad
\eta=L(m+\lambda w_1)^2+\lambda^2Q_0.
\]

Then

\[
P_N(\text{reject})=
E\left[F_{\chi_d^2(\eta)}
\left(F^{-1}_{\chi_d^2(\nu)}(1-\varepsilon_{\rm test})\right)\right].
\tag{6.3}
\]

For a general direct upper bound from the criterion of Appendix A.4, choose centre functions x_m(H),l_m(H) and probabilities q_m(H), with sum q_m≤1. Use their radius-t balls, and otherwise a trusted fallback of failure ε. It suffices to certify

\[
\int\sum_m q_m p_{\ell_0}\,dP_{\ell_0}^H\ge1-\delta,
\quad
\sup_\ell\int\sum_m q_m(1-p_\ell)\,dP_\ell^H\le\delta-\varepsilon.
\tag{6.4}
\]

A finite H partition and finite centre set give a linear programme for the q_m values. The inequalities must then be validated over the full parameter space.

### Certification difficulties

1. A centre grid alone has the wrong direction for a lower certificate: it underestimates best Bayes success and can overestimate Bayes failure. Use a validated global upper bound for the centre supremum, or a lower bound for the weighted-miss infimum.
2. Use log likelihoods, noncentral-chi-square survival probabilities, and the scaled-Bessel representation ψ_d(t)=Γ(d/2)(2/t)^{d/2−1}I_{d/2−1}(t). Never subtract a CDF numerically from one to obtain an e^{-L} tail.
3. Ordinary Monte Carlo is unsuitable for certification. Work in contact-centred coordinates and divide failure integrands by δ before numerical evaluation. Rigorous truncation and integration errors must be small relative to δ.
4. A continuum length grid can be controlled without exponentially small mesh. For a fixed invariant failure event E and r_b=sqrt(B), Gaussian testing gives

   \[
   P_{r_b+h}(E)\le
   \Phi\!\left[\Phi^{-1}(P_{r_b}(E))+
   \sqrt{L(\Gamma^{-1})_{ff}}|h|\right].
   \]

   At probability e^{-L}, mesh O(1/L) in r_b gives a fixed relative allowance. For the exact conditional test, competing-length gridding is unnecessary.
5. Restrict small-report support to tr(H)≤T0. The tail over very large B is bounded by the noncentral-chi-square lower tail F_{χ²_d(LB||a_f||²)}(LT0), which gives a finite truncation point.
6. The exploratory SciPy inverse noncentral-chi-square tail failed in this calculation at levels such as e^{-500}, despite that number being representable. The exploratory check (not included in this repository) stops at L=200. Use validated log-tail inversion or arbitrary precision for larger L.

## 7. Prior work and remaining work

The references below supply the relevant sharp-testing methods or adjacent confidence-set theory. None is being invoked as a theorem that already proves the specific confidence-radius discontinuity here. (Note added for this repository: none of these references has been checked against its primary source; titles, DOIs and section numbers are as the derivation gives them.)

1. **R. R. Bahadur and R. Ranga Rao (1960).** “On Deviations of the Sample Mean.” *Annals of Mathematical Statistics* 31(4), 1015–1027. DOI: [10.1214/aoms/1177705674](https://doi.org/10.1214/aoms/1177705674). Relevant part: the nonlattice sharp large-deviation result, with its exponential factor and n^{-1/2} prefactor. This is the classical source of the precision needed to move a boundary by (log L)/L and then 1/L.
2. **N. R. Chaganty and J. Sethuraman (1993).** “Strong Large Deviation and Local Limit Theorems.” *Annals of Probability* 21(3), 1671–1690. DOI: [10.1214/aop/1176989136](https://doi.org/10.1214/aop/1176989136). Relevant part: Section 3, especially Theorem 3.3, for strong nonlattice tail asymptotics. The constants in this report are derived directly from the Wishart and spherical densities rather than assumed from a generic rate theorem.
3. **G. Vazquez-Vilar, A. Guillén i Fàbregas, T. Koch and A. Lancho (2018).** “Saddlepoint Approximation of the Error Probability of Binary Hypothesis Testing.” *IEEE ISIT 2018*, 2306–2310. DOI: [10.1109/ISIT.2018.8437503](https://doi.org/10.1109/ISIT.2018.8437503). Relevant parts: Section III, Lemma 2 and Theorems 1–2; Section III-B treats both errors exponentially small. This is particularly close to retaining the two opposite-tail prefactors in the present calculation. [Author-hosted paper](https://www.upf.edu/documents/221459052/223029037/isit2018_ht_sp.pdf).
4. **V. Lungu and I. Kontoyiannis (2024).** “Finite-sample expansions for the optimal error probability in asymmetric binary hypothesis testing.” [arXiv:2404.09605](https://arxiv.org/abs/2404.09605). Relevant parts: Sections 1.2–1.3 and Section 3, Theorems 3.1–3.2, concerning explicit finite-sample constants when one error is exponentially constrained. Their discussion also points to Csiszár–Longo's logarithmic correction and earlier exact constant work. This source concerns simple hypotheses, so it does not settle the local length-mixture issue.
5. **Y.-W. Huang and P. Moulin (2014).** “Strong large deviations for composite hypothesis testing.” *IEEE ISIT 2014*, 556–560. DOI: [10.1109/ISIT.2014.6874894](https://doi.org/10.1109/ISIT.2014.6874894). Relevant scope, verified from the authors' institutional record: generalized Neyman–Pearson testing against a finite family and refined achievable error vectors. I did not verify a numbered theorem from its full text, so no such theorem is used as a premise. Its finite composite setting differs from the continuous local length nuisance here.
6. **A. D. Bull and R. Nickl (2013).** “Adaptive confidence sets in L².” *Probability Theory and Related Fields* 156, 889–919. DOI: [10.1007/s00440-012-0446-z](https://doi.org/10.1007/s00440-012-0446-z). Relevant scope: the testing obstruction to honest adaptive confidence sets and the need to remove critical regions in some regimes. It is adjacent structural prior work; it does not locate this radius jump to an additive 1/L constant. No result from it is used in the proofs above.

**Search conclusion.** I did not find a prior result identifying this particular discontinuity of an optimal confidence-ball radius at the 1/L scale, or a result that assigns a sequence-independent height at the critical z. That is a limited search finding, not a claim that no such work exists.

### Remaining work

The regular worked-design strict-side theorem appears to be a realistic target. The main ingredients are already explicit here: the exact minimax criterion, full density prefactors, finite strict-lift witnesses, an analytically solved least-favourable Gaussian length mixture, an exact uniformly calibrated upper test, and a scalar interval certificate.

The remaining work for a submission-ready proof is to write the uniform full-Gram witness estimates and conditional concentration bounds in complete detail; give the compact/noncompact decomposition for the global Laplace calculation; and connect the revealed and union-ball calibrations to exact finite-sample honesty with o(δ) error. The proof sketches above identify the needed inequalities. The numerical constant itself does not require further optimization over arbitrary mixing measures.

A rigorously certified finite-L lower/upper radius bracket is a separate computational deliverable; the finite-L checks of Section 4 do not supply it. A theorem selecting the width on the particular equality path z_n≡z_*, or a full description of the finer shrinking interpolation layer, requires additional analysis. The statement that z_n→z_* alone selects one height is already disproved by continuity and the strict-side result. Degenerate contacts, including a competing minimizing length at zero, require a different local nuisance analysis and are outside the theorem claimed here.

## Appendix A. Model, notation and known theory

This appendix restates, in the notation used above, the manuscript's model and results that the derivation starts from (supplement, Section "The complete configuration of several biases"). Sections A.1–A.4 are taken as known; Section 1 above checks A.4. A.6 records the conjecture that Section 2 examines.

### A.1 Model
Three study means $X=[X_0,X_1,X_2]\in\mathbb R^{d\times 3}$. The $d$ rows of errors are independent Gaussian with the same known positive definite covariance $\Gamma/n$ ($3\times3$). $\mathbb E X_j=\theta+b_j$ with $b_0=0$ and $\theta\in\mathbb R^d$ unrestricted. Study 0 is trusted. Promise: at least one of $b_1,b_2$ is zero; the analyst does not know which. Label $i\in\{1,2\}$ means $b_i=0$; write $f=3-i$.

A (possibly randomized) procedure reports a Euclidean ball $C$. It is honest if $P_{\theta,b}(\theta\in C)\ge 1-\delta$ for every $\theta$ and every allowed $b$. For a subclass $\mathcal H$ of allowed biases,
$$R(\mathcal H)=\inf_{\text{honest }C}\ \inf\{r:\ \inf_{\theta,\,b\in\mathcal H}P_{\theta,b}(\theta\in C,\ \mathrm{rad}(C)\le r)\ge 1-\delta\}.$$
Coverage and the width bound are required on the same event; the procedure in the infimum may be designed for $\mathcal H$. Let $L=\log(1/\delta)\to\infty$, $v=d/L\to\tau\in(0,\infty)$, and let $W_{i,n}(B)$ be $n/L$ times $R^2$ on the sphere $\{b_i=0,\ n\|b_f\|^2/L=B\}$, with coverage required under either label.

### A.2 Known limit theory
Notation. $D=(e_1-e_0,\,e_2-e_0)$, $C=D^\top\Gamma D$, diagnostic Gram $H=(n/L)(XD)^\top(XD)$ ($2\times2$).

Central Gram cost for $k$ columns with row covariance $G/L$: $\mathcal W_{v,G}(T)=\tfrac12\{\mathrm{tr}(G^{-1}T)-kv-v\log\det(G^{-1/2}TG^{-1/2}/v)\}$, $T\succ0$.
Joint cost when the columns in $A$ have mean zero and the other means are free: $\mathcal I_{v,G,A}(S)=\min_{0\prec T\preceq S}\{\mathcal W_{v,G}(T)+\tfrac12\mathrm{tr}[G_{AA}^{-1}(S-T)_{AA}]\}$.
Feasible latent Grams under label $j$: $\mathcal F_{v,j}(H)=\{S\succ0:\ D^\top SD=H,\ \mathcal I_{v,\Gamma,\{0,j\}}(S)\le1\}$, $S$ the Gram of $\sqrt{n/L}\,(X-\theta\mathbf 1^\top)$.

Diagnostic cost on a prescribed sphere: with $h_f=e_f^\top C^{-1}e_f$, $z_f(H)=e_f^\top C^{-1}HC^{-1}e_f$,
$$A_v(x)=\sup_{|u|<1}\{xu+(v/2)\log(1-u^2)\},\quad N_{v,i}(H,B)=\mathcal W_{v,C}(H)+Bh_f/2-A_v(\sqrt{Bz_f}),\quad J_{v,i}(H)=\min_{b\ge0}N_{v,i}(H,b).$$
($N_{v,i}$ is the large-deviation rate of the diagnostic Gram when label $i$ holds and the biased column $f$ has squared length $B$; the minimizing squared length in $J$ is $(z_f-vh_f)_+/h_f^2$.)
Contact: $B_i^*(v)=\max\{B:\ N_{v,i}(H,B)\le1,\ J_{v,f}(H)\le1\ \text{for some }H\succ0\}$; the maximizing $H_*$ is unique and both costs equal one there.

Values. With $g(S)=(\mathbf 1^\top S^{-1}\mathbf 1)^{-1}$: $F_{v,i}(B)=\max\{g(S):\ S\in\mathcal F_{v,i}(H),\ N_{v,i}(H,B)\le1\}$ (label revealed) and
$M_{v,i}(B)=\max\{g(pS_1+(1-p)S_2):\ N_{v,i}(H,B)\le1,\ 0\le p\le1,\ S_j\in\mathcal F_{v,j}(H)\}$.

Theorem A. If $d/L\to\tau$ and $B_n\to B\ne B_i^*(\tau)$, then $W_{i,n}(B_n)\to\max\{F_{\tau,i}(B),M_{\tau,i}(B)\}$ for $B<B_i^*(\tau)$ and $\to F_{\tau,i}(B)$ for $B>B_i^*(\tau)$. One honest ball attains this on both labels. At $B=B_i^*(\tau)$ exactly, with $|d-\tau L|=O(1)$, the value is $F$.

Worked design ($\tau=1$): $\Gamma=\begin{pmatrix}1&1/20&0\\1/20&1/8&1/40\\0&1/40&1/5\end{pmatrix}$. Contact $c=\sqrt{B_i^*(1)}$, left limit, value at contact (manuscript table): label 1: 3.14935, 1.95153, 0.53574; label 2: 2.91067, 2.02179, 0.74450. The two left limits are low in the fifth decimal; recomputed values are 1.95155 and 2.02182 (`comparison.md`).

### A.3 What is known about the transition
Put $\rho_{v,i}(B)=\min_H\max\{N_{v,i}(H,B),J_{v,f}(H)\}$ and
$$z_n=L[1-\rho_{v,i}(B_n)]-\tfrac12\log L .$$
Known: when $v\to1$ and $B_n\to B_i^*(1)$, the limit of $W_{i,n}(B_n)$ is the revealed value $F$ if $z_n\to-\infty$ and the closed left value if $z_n\to+\infty$. For $d=L+O(1)$ the transition is centred at $B_i^*(1)-\beta_i(\log L)/L$, $\beta_i=1/(2\rho_{1,i}'(B_i^*(1)))$, $\beta_1\simeq4.805$, $\beta_2\simeq4.104$.

Ingredients of the known proof. At the common minimum $H_B$ the two costs have opposing nonzero gradients, $\nabla_HN+w\nabla_HJ=0$, $w>0$, and $\rho'=\partial_BN/(1+w)$. Upper bound: a calibrated test at the contact has nominal rejection probability at most a constant times $\delta\exp\{L\Delta\,\partial_BN-\tfrac12(1+w)\log L\}$, $\Delta=B_i^*(v)-B_n$. Converse: for the nominal orbit and for the competing orbit at the minimizing length (uniform direction on each), the densities of $H$ on compact positive definite sets are within constant factors of $L^{3/2}\exp(-LN_{v,j}(H,b))$; on a box around $H_B$ of width $1/L$ along the common normal and $1/\sqrt L$ in the two tangent directions each law has mass comparable to $L^{-1/2}e^{-\rho L}$. Given $H$ in that box, the competing full Gram concentrates at one lift $S_f^*$; on the true label there are strictly feasible lifts $S_i$ with joint density at least $e^{-(1-\eta)L}$. A report whose radius is below the mixed value must then miss at $S_i$ or at $S_f^*$.

### A.4 Exact finite-sample criterion
Reduce to the all-study generalized least-squares estimate and the whitened differences $Z\in\mathbb R^{d\times2}$ (noise entries i.i.d. $N(0,1/L)$); in this section $H=Z^\top Z$. Let $a_f=C^{-1/2}e_f$, $\alpha=\Gamma^{-1}\mathbf 1/(\mathbf 1^\top\Gamma^{-1}\mathbf 1)$, $s=(\mathbf 1^\top\Gamma^{-1}\mathbf 1)^{-1}$. In state $\ell=(i,B)$ with bias direction $u$ (unit vector): $Z$ has mean $\sqrt B\,u\,a_f^\top$; the scaled all-study estimate has mean (scaled target) $+\alpha_f\sqrt B\,u$ and independent noise of covariance $sI/L$. With $\psi_d(t)=\mathbb E\exp(tU_1)$, $U$ uniform on the unit sphere of $\mathbb R^d$, the density of $H$ relative to its central law $P_0^H$ is
$$f_\ell(H)=e^{-LB\|a_f\|^2/2}\,\psi_d\!\big(L\sqrt{B\,a_f^\top Ha_f}\big).$$
Take the two columns of $ZH^{-1/2}$ as the first coordinate axes. For $d\ge4$ the first three coordinates $\zeta$ of the uniform direction have density proportional to $(1-\|\zeta\|^2)^{(d-5)/2}$ on the unit ball of $\mathbb R^3$; given the data this is multiplied by $\exp(L\sqrt B\,\zeta_{1:2}^\top H^{1/2}a_f)/\psi_d(L\sqrt{Ba_f^\top Ha_f})$. For a centre offset with first coordinates $x\in\mathbb R^2$ and perpendicular length $l\ge0$, let $p_\ell(t,x,l,H)$ be the expectation under this tilted density of
$$\Pr\{\chi_d^2(\lambda)\le Lt^2/s\},\qquad\lambda=\tfrac Ls\{\|x\|^2+l^2+\alpha_f^2B+2\alpha_f\sqrt B(x^\top\zeta_{1:2}+l\zeta_3)\}$$
(the conditional coverage of a ball of scaled radius $t$). Prescribe caps $w_\ell$ (take $w_\ell=\infty$ where only coverage is required). For a finite prior $\pi$ on (label, squared length), $W_\ell=\pi_\ell f_\ell(H)$, $\mathcal T_\pi$ the finite cap values on its support,
$$S(\pi,w)=\int\max\Big\{\sum_{w_\ell=\infty}W_\ell,\ \max_{t\in\mathcal T_\pi}\ \sup_{x\in\mathbb R^2,\,l\ge0}\sum_{\ell:\,w_\ell\ge t}W_\ell\,p_\ell(t,x,l,H)\Big\}\,dP_0^H .$$
The manuscript's claim, checked in Section 1 above: $1-\inf_\pi S(\pi,w)$ is the exact minimax joint failure probability; one finite cap, inverted at $e^{-L}$, gives the sharp radius at a moving sphere.

### A.5 The open question
For $z_n\to z\in\mathbb R$ (take $d=L+O(1)$ first), **what is $\lim W_{i,n}(B_n)$?** The manuscript assigns no limiting height inside this window.

### A.6 The conjecture examined (stated before this derivation; unverified)
(H1) *Two values.* For a radius strictly between the revealed value and the closed left value, the requirements do not depend on the radius to leading order: a small report at a diagnostic near $H_B$ either fails at a strictly feasible true-label lift (never affordable, since that lift has probability far above $\delta$) or misses under the competing label with conditional probability tending to one. So the limit, as a function of $z$, takes only the two known values, with a single threshold $z_i^*$.
(H2) *The threshold is a testing constant.* In local coordinates around $H_B$ ($u$ along the common normal on the scale $1/L$, $t\in\mathbb R^2$ tangential on the scale $1/\sqrt L$) the nominal law and the competing laws (indexed by the competing squared length in a $1/\sqrt L$ neighbourhood of its minimizer) have explicit densities of the form $\delta e^{z}\kappa\exp(\mp a u-\text{quadratic in }t)$. A width below the closed left value is attainable in the limit if and only if some region $A$ has nominal mass at most $\delta$ while its complement has mass at most $\delta$ under every competing law. Then $z_i^*$ is the value of an explicit minimax Neyman–Pearson problem, and it depends on the exact constants $\kappa$ (the prefactors of the noncentral Gram densities), not only on exponents.

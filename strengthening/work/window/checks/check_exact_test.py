"""Monte Carlo check of the distributional claim behind the exact upper test of ../independent_derivation.md (Section 4): on the competing face
(studies 0 and f unbiased, study i biased by an arbitrary vector), with V = Delta_f/sqrt(C_ff),
W = (Delta_i - (C_if/C_ff) Delta_f)/sqrt(s_c), R = |W|^2, T = |V + lam W|^2, lam = -C_if/sqrt(det C):
L*T given W is noncentral chi-square(d, L*lam^2*R), so P(L T >= upper-q quantile) = q for every bias vector."""
import numpy as np
from scipy.stats import ncx2
G = np.array([[1, 1/20, 0], [1/20, 1/8, 1/40], [0, 1/40, 1/5]]); D = np.array([[-1, -1], [1, 0], [0, 1]])
C = D.T@G@D; ch = np.linalg.cholesky(G); rng = np.random.default_rng(20261209)
for i in (1, 2):
    f = 3 - i; Cff, Cif, Cii = C[f-1, f-1], C[0, 1], C[i-1, i-1]; sc = Cii - Cif**2/Cff; lam = -Cif/np.sqrt(np.linalg.det(C))
    for d, L, blen in ((20, 20., 0.), (20, 20., 3.), (40, 25., 7.), (15, 30., 40.)):
        n = 200000; q = .1
        bias = rng.standard_normal(d); bias *= blen/np.linalg.norm(bias) if blen else 0
        X = rng.standard_normal((n, d, 3))@ch.T/np.sqrt(L)          # study errors in units sqrt(L/n)
        X[:, :, i] += bias                                           # arbitrary fixed bias vector in study i
        Df, Di = X[:, :, f] - X[:, :, 0], X[:, :, i] - X[:, :, 0]
        V = Df/np.sqrt(Cff); W = (Di - Cif/Cff*Df)/np.sqrt(sc)
        Rr = (W**2).sum(1); T = ((V + lam*W)**2).sum(1)
        acc = (L*T >= ncx2.isf(q, d, L*lam**2*Rr)).mean()
        print(f"label {i}, d={d}, L={L:g}, |bias|={blen:g}: gamma={lam**2:.6f}  P(accept) = {acc:.4f} (claimed {q}; s.e. {np.sqrt(q*(1-q)/n):.4f})")

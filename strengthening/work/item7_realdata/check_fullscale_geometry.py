"""Whitened geometry of the two candidate full-scale datasets (10 Dec 2026).  Data read as data only.
usage: python -I check_fullscale_geometry.py census_healthcare.npz withheldfinaldataset_Fig7.csv
Estimators: with-replacement draws from the fixed frame; group j contribution 1{G=j} L / p_j (p_j = frame share).
B_W = sqrt(n b' Cov(U)^-1 b): bias length in the coordinates where the trusted estimator has identity covariance.
lambda = eigenvalues of Cov(A) relative to Cov(U): auxiliary/trusted variance per jointly diagonal coordinate at m = n."""
import sys, csv, numpy as np
from scipy.linalg import eigh
def geom(name, L, Q, g, k):
    p = np.bincount(g, minlength=k)/g.size
    U = np.stack([(g == j)*L/p[j] for j in range(k)], 1); A = np.stack([(g == j)*Q/p[j] for j in range(k)], 1)
    b = A.mean(0) - U.mean(0); CU = np.cov(U.T); CA = np.cov(A.T)
    lam, W = eigh(CA, CU)                       # W' CU W = I, W' CA W = diag(lam)
    bw = W.T @ b                                # bias in the jointly diagonal coordinates, per sqrt(n)
    corr = CU/np.sqrt(np.outer(np.diag(CU), np.diag(CU))); off = corr[~np.eye(k, dtype=bool)]
    print(f"{name}: frame {g.size}, d={k}, smallest group share {p.min():.4f} (expected draws at n=500: {500*p.min():.1f})")
    print(f"   trusted correlations between coordinates: min {off.min():.4f}, max {off.max():.4f}")
    print(f"   variance ratio auxiliary/trusted at m=n, per coordinate: min {lam.min():.4f}, max {lam.max():.4f}; trace ratio {np.trace(CA)/np.trace(CU):.4f}")
    for mr in (1, 5, 20): print(f"   m={mr}n: standard-error ratio range {np.sqrt(lam.min()/mr):.4f} to {np.sqrt(lam.max()/mr):.4f}")
    for n in (500, 1000, 2000, 5000, 10000):
        print(f"   n={n}: B_W={np.sqrt(n)*np.linalg.norm(bw):.3f}  B_D={np.sqrt(n*np.sum(b**2/np.diag(CU))):.3f}")
z = np.load(sys.argv[1], allow_pickle=False); Y, Yh, inc = z['Y'].astype(float), z['Yhat'].astype(float), z['X'][:, 0].astype(float)
g = np.searchsorted(np.array([10e3, 20e3, 30e3, 40e3, 50e3, 65e3, 80e3, 100e3, 150e3]), inc, side='right')
geom("census insurance prediction", Y, Yh, g, 10)
R = list(csv.DictReader(open(sys.argv[2], encoding='utf-8', errors='replace')))
f = lambda x: float(x) if x not in ('', 'NA', 'NaN') else np.nan; keys = {}
for r_ in R:
    v = [f(r_.get(c, '')) for c in ('PM25FM', 'PM25cf1', 'PM25PAcor_withholding')]
    if not any(np.isnan(v)): keys.setdefault((r_['State'], r_['ID'], r_['Date']), []).append(v)
K = [(k[0], *np.mean(v, 0)) for k, v in keys.items()]
st = sorted({s for s, *_ in K if sum(1 for t in K if t[0] == s) >= 120}); K = [t for t in K if t[0] in st]
gi = np.array([st.index(t[0]) for t in K]); FM, raw, cor = (np.array([t[i] for t in K]) for i in (1, 2, 3))
geom("air sensors, corrected", FM, cor, gi, len(st)); geom("air sensors, raw", FM, raw, gi, len(st))

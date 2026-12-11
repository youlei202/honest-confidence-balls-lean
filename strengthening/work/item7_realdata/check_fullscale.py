"""Independent check of the full-scale one-auxiliary experiment (10 Dec 2026).  Own resampling code; uses only the
rule parameters printed in the report's calibration table.  Data read as data only.
usage: python -I check_fullscale.py census_healthcare.npz withheldfinaldataset_Fig7.csv"""
import sys, csv, numpy as np
from scipy.linalg import eigh
from scipy.stats import chi2
q = chi2.ppf(.95, 10); a = 5.163
def rule(X, Y, G, w, k):
    D = Y - X; D2 = (D**2).sum(1); inner = D2 <= G
    wt = np.where(inner, w, np.minimum(1, a/D2)); hit = ((X + wt[:, None]*D)**2).sum(1) <= np.where(inner, k, q)
    return hit, inner
def conditional(name, G, w, k, rng, N=2_000_000):
    out = []
    for s in (0, 2, 4.46, 4.82, 6, 8, 12, 16, 40):
        X = rng.standard_normal((N, 10)); Y = np.zeros((N, 10)); Y[:, 0] = s; hit, _ = rule(X, Y, G, w, k); out.append(f"{s:g}: {hit.mean():.4f}")
    print(f"   conditional coverage given the auxiliary at distance s from the truth ({name}; se .00015): " + "  ".join(out))
def frame(L, Q, g, k):
    p = np.bincount(g, minlength=k)/g.size
    U = np.stack([(g == j)*L/p[j] for j in range(k)], 1); A = np.stack([(g == j)*Q/p[j] for j in range(k)], 1)
    lam, W = eigh(np.cov(A.T, bias=True), np.cov(U.T, bias=True)); return p, U.mean(0), W
def resample(name, L, Q, g, n, mr, par, reps, rng, chunk):
    k = 10; p, mu, W = frame(L, Q, g, k); N = g.size; m = mr*n; H = np.zeros(4); done = 0
    while done < reps:
        c = min(chunk, reps - done); off = np.repeat(np.arange(c)*k, n)
        i = rng.integers(N, size=c*n); xb = np.bincount(off + g[i], weights=L[i], minlength=c*k).reshape(c, k)/(n*p)
        yb = np.zeros((c, k))
        for r in range(c):                      # auxiliary draws one replicate at a time (m is large)
            j = rng.integers(N, size=m); yb[r] = np.bincount(g[j], weights=Q[j], minlength=k)/(m*p)
        X = np.sqrt(n)*(xb - mu) @ W; Y = np.sqrt(n)*(yb - mu) @ W
        hit, inner = rule(X, Y, *par); t = (X**2).sum(1) <= q
        H += [t.sum(), hit.sum(), (hit & inner).sum(), inner.sum()]; done += c
    t, h, j, i_ = H/reps; se = np.sqrt(.05*.95/reps)
    print(f"{name} n={n} m={mr}n ({reps} resamples, se about {se:.4f}): trusted {t:.4f}  gated {h:.4f}  smaller and covered {j:.4f}  inner branch {i_:.4f}")
rng = np.random.default_rng(2026121005)
z = np.load(sys.argv[1], allow_pickle=False); Yc, Yh, inc = z['Y'].astype(float), z['Yhat'].astype(float), z['X'][:, 0].astype(float)
gc = np.searchsorted(np.array([10e3, 20e3, 30e3, 40e3, 50e3, 65e3, 80e3, 100e3, 150e3]), inc, side='right')
R = list(csv.DictReader(open(sys.argv[2], encoding='utf-8', errors='replace')))
f = lambda x: float(x) if x not in ('', 'NA', 'NaN') else np.nan; keys = {}
for r_ in R:
    v = [f(r_.get(c, '')) for c in ('PM25FM', 'PM25cf1', 'PM25PAcor_withholding')]
    if not any(np.isnan(v)): keys.setdefault((r_['State'], r_['ID'], r_['Date']), []).append(v)
K = [(k_[0], *np.mean(v, 0)) for k_, v in keys.items()]
st = sorted({s for s, *_ in K if sum(1 for t in K if t[0] == s) >= 120}); K = [t for t in K if t[0] in st]
gs = np.array([st.index(t[0]) for t in K]); FM, raw, cor = (np.array([t[i] for t in K]) for i in (1, 2, 3))
PC, PS, PR = (19.349299, .31, 9.93), (19.493240, .31, 9.98), (21.501566, .31, 10.62)
print(f"trusted squared radius {q:.6f}; inner/trusted radius: census {np.sqrt(PC[2]/q):.5f}, corrected {np.sqrt(PS[2]/q):.5f}, raw {np.sqrt(PR[2]/q):.5f}")
conditional("census m=20n", *PC, rng); conditional("raw m=20n", *PR, rng)
resample("census", Yc, Yh, gc, 500, 20, PC, 40000, rng, 4000)
resample("census", Yc, Yh, gc, 5000, 20, PC, 10000, rng, 1000)
resample("sensor corrected", FM, cor, gs, 1000, 20, PS, 40000, rng, 4000)
resample("sensor corrected", FM, cor, gs, 2000, 20, PS, 40000, rng, 4000)
resample("sensor corrected", FM, cor, gs, 5000, 20, PS, 10000, rng, 1000)
resample("sensor raw", FM, raw, gs, 1000, 20, PR, 40000, rng, 4000)

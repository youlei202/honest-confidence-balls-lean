"""Independent check of the second full-scale run (cholesterol d = 12, galaxy labels d = 20), 10 Dec 2026.
Own resampling code; rule parameters copied from the report's calibration table.  Data read as data only.
usage: python -I check_fullscale2.py P_TCHOL.xpt P_BIOPRO.xpt P_DEMO.xpt galaxies.npz"""
import sys, struct, numpy as np
from scipy.linalg import eigh
from scipy.stats import chi2
def read_xpt(path, want):
    raw = open(path, 'rb').read(); i = raw.index(b'HEADER RECORD*******NAMESTR HEADER RECORD!!!!!!!'); nvar = int(raw[i+54:i+58]); p = i + 80; cols = []
    for v in range(nvar):
        ntype, _, nlng, _, name = struct.unpack('>hhhh8s', raw[p:p+16]); npos = struct.unpack('>l', raw[p+84:p+88])[0]
        cols.append((name.decode().strip(), ntype, nlng, npos)); p += 140
    j = raw.index(b'HEADER RECORD*******OBS     HEADER RECORD!!!!!!!', p) + 80; rowlen = sum(c[2] for c in cols)
    body = np.frombuffer(raw[j:j + (len(raw) - j)//rowlen*rowlen], dtype=np.uint8).reshape(-1, rowlen); body = body[~(body == 0x20).all(1)]
    out = {}
    for name, ntype, nlng, npos in cols:
        if name in want:
            u = np.ascontiguousarray(body[:, npos:npos+8]).view('>u8')[:, 0]; frac = (u & np.uint64(0x00ffffffffffffff)).astype(float)
            ex = ((u >> np.uint64(56)) & np.uint64(0x7f)).astype(float); val = np.where(u >> np.uint64(63), -1.0, 1.0)*frac/2.0**56*16.0**(ex - 64)
            out[name] = np.where((frac == 0) & (body[:, npos] != 0), np.nan, val)
    return out
def rule(X, Y, q, a, G, w, k):
    D = Y - X; D2 = (D**2).sum(1); inner = D2 <= G
    wt = np.where(inner, w, np.minimum(1, a/D2)); hit = ((X + wt[:, None]*D)**2).sum(1) <= np.where(inner, k, q)
    return hit, inner
def conditional(name, d, par, rng, grid, N=1_000_000):
    q = chi2.ppf(.95, d); out = []
    for s in grid:
        X = rng.standard_normal((N, d)); Y = np.zeros((N, d)); Y[:, 0] = s; hit, _ = rule(X, Y, q, *par); out.append(f"{s:g}: {hit.mean():.4f}")
    print(f"   conditional coverage given the auxiliary at distance s ({name}, d={d}; inner/trusted radius {np.sqrt(par[3]/q):.5f}; se .0002): " + "  ".join(out))
def resample(name, L, Q, g, k, n, mr, par, reps, rng, chunk):
    q = chi2.ppf(.95, k); p = np.bincount(g, minlength=k)/g.size
    U = np.stack([(g == j)*L/p[j] for j in range(k)], 1); A = np.stack([(g == j)*Q/p[j] for j in range(k)], 1); mu = U.mean(0)
    lam, W = eigh(np.cov(A.T, bias=True), np.cov(U.T, bias=True)); BW = np.sqrt(n)*np.linalg.norm((A.mean(0) - mu) @ W)
    N = g.size; m = mr*n; H = np.zeros(4); done = 0
    while done < reps:
        c = min(chunk, reps - done); off = np.repeat(np.arange(c)*k, n)
        i = rng.integers(N, size=c*n); xb = np.bincount(off + g[i], weights=L[i], minlength=c*k).reshape(c, k)/(n*p); yb = np.zeros((c, k))
        for r in range(c):
            j = rng.integers(N, size=m); yb[r] = np.bincount(g[j], weights=Q[j], minlength=k)/(m*p)
        X = np.sqrt(n)*(xb - mu) @ W; Y = np.sqrt(n)*(yb - mu) @ W; hit, inner = rule(X, Y, q, *par); t = (X**2).sum(1) <= q
        H += [t.sum(), hit.sum(), (hit & inner).sum(), inner.sum()]; done += c
    t, h, j, i_ = H/reps
    print(f"{name} n={n} m={mr}n: B_W {BW:.3f}; {reps} resamples (se about {np.sqrt(.05*.95/reps):.4f}): trusted {t:.4f}  gated {h:.4f}  smaller and covered {j:.4f}  inner branch {i_:.4f}")
rng = np.random.default_rng(2026121006)
t, bio, dem = read_xpt(sys.argv[1], {'SEQN', 'LBXTC'}), read_xpt(sys.argv[2], {'SEQN', 'LBXSCH'}), read_xpt(sys.argv[3], {'SEQN', 'RIAGENDR', 'RIDAGEYR'})
D = {int(s): (g_, a_) for s, g_, a_ in zip(dem['SEQN'], dem['RIAGENDR'], dem['RIDAGEYR'])}; Bm = {int(s): v for s, v in zip(bio['SEQN'], bio['LBXSCH'])}
A = np.array([(D[int(s)][0], D[int(s)][1], v, Bm[int(s)]) for s, v in zip(t['SEQN'], t['LBXTC']) if int(s) in D and int(s) in Bm and not np.isnan(v) and not np.isnan(Bm[int(s)]) and D[int(s)][1] >= 20])
gN = ((A[:, 0].astype(int) - 1)*6 + np.minimum((A[:, 1]//10).astype(int), 7) - 2)
z = np.load(sys.argv[4], allow_pickle=False); Y, Yh = z['Y'].astype(float), z['Yhat'].astype(float); keep = (Yh >= .1) & (Yh <= .9); Y, Yh = Y[keep], Yh[keep]
o = np.argsort(Yh, kind='stable'); gG = np.empty(len(o), int)
for k_, idx in enumerate(np.array_split(o, 20)): gG[idx] = k_
PN, PG = (6.802, 22.381122, .33, 10.82), (13.452, 32.061379, .40, 13.83)
conditional("cholesterol m=20n", 12, PN, rng, (0, 3, 4.54, 6, 10, 16, 40)); conditional("galaxy m=20n", 20, PG, rng, (0, 3, 4.87, 6, 10, 16, 40))
resample("cholesterol", A[:, 2], A[:, 3], gN, 12, 1000, 20, PN, 40000, rng, 4000)
resample("cholesterol", A[:, 2], A[:, 3], gN, 12, 5000, 20, PN, 10000, rng, 1000)
resample("galaxy", Y, Yh, gG, 20, 500, 20, PG, 40000, rng, 4000)
resample("galaxy", Y, Yh, gG, 20, 2000, 20, PG, 40000, rng, 2000)
resample("galaxy", Y, Yh, gG, 20, 5000, 20, PG, 10000, rng, 1000)

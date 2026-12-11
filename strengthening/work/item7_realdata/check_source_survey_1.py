"""Check of two claims in the first data-source survey against the primary files (10 Dec 2026).  Data read as data only.
usage: python -I check_source_survey_1.py census_healthcare.npz withheldfinaldataset_Fig7.csv
B_D = || diag(V_X)^(-1/2) b ||_2, b = auxiliary mean minus truth for each target, V_X = covariance of the trusted estimator
at sample size n (with-replacement draws from the full frame; contribution 1{G=j} L / p_j for group j)."""
import sys, csv, io
import numpy as np
z = np.load(sys.argv[1], allow_pickle=False)
print("npz arrays:", {k: z[k].shape for k in z.files})
Y, Yh, inc = z['Y'].astype(float), z['Yhat'].astype(float), z['X'][:, 0].astype(float)
edges = np.array([10e3, 20e3, 30e3, 40e3, 50e3, 65e3, 80e3, 100e3, 150e3])
g = np.searchsorted(edges, inc, side='right'); cnt = np.bincount(g, minlength=10)
print("rows:", Y.size, "| band counts:", cnt.tolist())
def BD(L, Q, g, k, ns):
    p = np.bincount(g, minlength=k)/g.size
    U = np.stack([(g == j)*L/p[j] for j in range(k)], 1); A = np.stack([(g == j)*Q/p[j] for j in range(k)], 1)
    b = A.mean(0) - U.mean(0); v = U.var(0)
    return b, {n: float(np.sqrt(np.sum(b**2/(v/n)))) for n in ns}
b, r = BD(Y, Yh, g, 10, (500, 1000, 2000))
print("ACS: bias per band (percentage points):", np.round(100*b, 2).tolist()); print("ACS B_D:", {n: round(v, 2) for n, v in r.items()}, "(survey: 0.30 / 0.42 / 0.60)")
R = list(csv.DictReader(io.StringIO(open(sys.argv[2], encoding='utf-8', errors='replace').read())))
print("PurpleAir columns:", list(R[0].keys())[:14], "| rows:", len(R))
f = lambda x: float(x) if x not in ('', 'NA', 'NaN') else np.nan
keys = {}
for r_ in R:
    v = [f(r_.get(c, '')) for c in ('PM25FM', 'PM25cf1', 'PM25PAcor_withholding')]
    if any(np.isnan(v)): continue
    keys.setdefault((r_['State'], r_['ID'], r_['Date']), []).append(v)
K = [(k[0], *np.mean(v, 0)) for k, v in keys.items()]; print("distinct (State, ID, Date) keys:", len(K))
st = sorted({s for s, *_ in K if sum(1 for t in K if t[0] == s) >= 120}); K = [t for t in K if t[0] in st]
print("states with at least 120 keys:", st, "| keys kept:", len(K))
gi = np.array([st.index(t[0]) for t in K]); FM, raw, cor = (np.array([t[i] for t in K]) for i in (1, 2, 3))
for name, Q in (('corrected', cor), ('raw', raw)):
    b, r = BD(FM, Q, gi, len(st), (500, 1000, 2000)); print(f"PurpleAir {name} B_D:", {n: round(v, 2) for n, v in r.items()})
print("(survey: corrected 1.63 / 2.30 / 3.26, raw 11.28 / 15.96 / 22.57)")

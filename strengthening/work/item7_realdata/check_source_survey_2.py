"""Check of the bias figures the second data-source survey reports for its three first choices, against the primary files (10 Dec 2026).
Data read as data only.  Own minimal reader for the SAS transport format (numeric variables).
usage: python -I check_source_survey_2.py P_TCHOL.xpt P_BIOPRO.xpt P_DEMO.xpt withheldfinaldataset_Fig7.csv galaxies.npz
B = sqrt(sum_h b_h^2 / ((1 - n_h/N_h) S_h^2 / n_h)): stratified sampling without replacement, b_h = auxiliary mean minus
reference mean in stratum h, S_h^2 with divisor N_h - 1."""
import sys, struct, csv, numpy as np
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
            assert ntype == 1 and nlng == 8
            u = np.ascontiguousarray(body[:, npos:npos+8]).view('>u8')[:, 0]; frac = (u & np.uint64(0x00ffffffffffffff)).astype(float)
            ex = ((u >> np.uint64(56)) & np.uint64(0x7f)).astype(float); val = np.where(u >> np.uint64(63), -1.0, 1.0)*frac/2.0**56*16.0**(ex - 64)
            out[name] = np.where((frac == 0) & (body[:, npos] != 0), np.nan, val)
    return out
def alloc(Nh, n):
    q = n*Nh/Nh.sum(); a = np.floor(q).astype(int); r = q - a
    for k in np.argsort(-r, kind='stable')[:n - a.sum()]: a[k] += 1
    return a
def B(ref, aux, strata, nh_of):
    H = sorted(set(strata.tolist())); Nh = np.array([(strata == h).sum() for h in H]); out = []
    b = np.array([aux[strata == h].mean() - ref[strata == h].mean() for h in H]); S2 = np.array([ref[strata == h].var(ddof=1) for h in H])
    for n in (500, 1000, 2000):
        nh = nh_of(Nh, n); out.append(float(np.sqrt(np.sum(b**2/((1 - nh/Nh)*S2/nh)))))
    return [round(x, 3) for x in out], Nh
t, bio, dem = read_xpt(sys.argv[1], {'SEQN', 'LBXTC'}), read_xpt(sys.argv[2], {'SEQN', 'LBXSCH'}), read_xpt(sys.argv[3], {'SEQN', 'RIAGENDR', 'RIDAGEYR'})
D = {int(s): (g, a) for s, g, a in zip(dem['SEQN'], dem['RIAGENDR'], dem['RIDAGEYR'])}; Bm = {int(s): v for s, v in zip(bio['SEQN'], bio['LBXSCH'])}
rows = [(D[int(s)][0], D[int(s)][1], v, Bm[int(s)]) for s, v in zip(t['SEQN'], t['LBXTC']) if int(s) in D and int(s) in Bm and not np.isnan(v) and not np.isnan(Bm[int(s)]) and D[int(s)][1] >= 20]
A = np.array(rows); band = np.minimum((A[:, 1]//10).astype(int), 7); st = (A[:, 0].astype(int)*10 + band)
r, Nh = B(A[:, 2], A[:, 3], st, alloc)
print(f"cholesterol pairs: N={len(A)} adults, 12 strata {Nh.tolist()}; allocation at n=1000 {alloc(Nh, 1000).tolist()}; B = {r}  (reported .247 / .362 / .553); correlation {np.corrcoef(A[:,2],A[:,3])[0,1]:.4f}, identical values {np.mean(A[:,2]==A[:,3]):.3f}")
R = [x for x in csv.DictReader(open(sys.argv[4], encoding='utf-8', errors='replace')) if x['Date'].startswith('2019')]
f = lambda x: float(x) if x not in ('', 'NA', 'NaN') else np.nan
E = np.array([[int(x['Date'][5:7]), f(x['PM25FM']), f(x['PM25PAcor_withholding']), f(x['PM25cf1'])] for x in R]); E = E[~np.isnan(E).any(1)]
rc, Nh = B(E[:, 1], E[:, 2], E[:, 0].astype(int), alloc); rr, _ = B(E[:, 1], E[:, 3], E[:, 0].astype(int), alloc)
print(f"air sensors, 2019 by month: N={len(E)} rows, strata {Nh.tolist()}; corrected B = {rc} (reported 2.315 / 3.377 / 5.129); raw B = {rr} (reported 22.936 / 33.488 / 50.785)")
z = np.load(sys.argv[5], allow_pickle=False); Y, Yh = z['Y'].astype(float), z['Yhat'].astype(float); keep = (Yh >= .1) & (Yh <= .9); Y, Yh = Y[keep], Yh[keep]
o = np.argsort(Yh, kind='stable'); lab = np.empty(len(o), int)
for k, idx in enumerate(np.array_split(o, 20)): lab[idx] = k
rg, Nh = B(Y, Yh, lab, lambda Nh, n: np.full(len(Nh), n//len(Nh)))
print(f"galaxy labels: {len(z['Y'])} rows, {keep.sum()} retained, strata sizes {sorted(set(Nh.tolist()))}; B = {rg} (reported 1.429 / 2.120 / 3.358)")

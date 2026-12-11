"""Independent check of part 1 (one auxiliary, vaccine data), 10 Dec 2026.  Own code; reads only the prepared CSV.
usage: python -I check_part1.py prepared/vaccine_waves.csv"""
import sys, csv, numpy as np
from scipy.stats import chi2
R = list(csv.DictReader(open(sys.argv[1])))
keepB = ['2021-01-11','2021-02-01','2021-02-22','2021-03-01','2021-03-22','2021-04-05','2021-04-19','2021-05-10']
P = {'A all': ('A', None, dict(G=20.50830, w=.36, k=10.60, a=5.958, c2=20.02493)),
     'B all': ('B', keepB, dict(G=17.08737, w=.30, k=9.72, a=3.526, c2=15.82199))}
rng = np.random.default_rng(20261210); N = 400_000
for name, (lab, keep, p) in P.items():
    rows = [r for r in R if (keep is None or r['wave_end'] in keep) and r[f'aux{lab}_aligned'] not in ('', 'nan')]
    f = lambda k: np.array([float(r[k]) for r in rows])
    se = f('trusted_se'); X0 = f('trusted_est')/se; Y0 = f(f'aux{lab}_aligned')/se; r = f(f'aux{lab}_se')/se; d = len(rows)
    q = chi2.ppf(.95, d); D = np.linalg.norm(Y0 - X0)
    print(f"{name}: d={d}  observed D={D:.4f}  gate sqrt(G)={np.sqrt(p['G']):.4f}  outer weight={min(1, p['a']/D**2):.5f}"
          f"  outer/trusted radius={np.sqrt(p['c2']/q):.5f}  inner/trusted radius={np.sqrt(p['k']/q):.5f}")
    u = (Y0 - X0)/D
    for L in (0, 2, 4, 4.75, 5.5, 8, 24):
        X = rng.standard_normal((N, d)); Y = L*u + r*rng.standard_normal((N, d)); Dv = Y - X; D2 = (Dv**2).sum(1)
        inner = D2 <= p['G']; wt = np.where(inner, p['w'], np.minimum(1, p['a']/D2))
        err = ((X + wt[:, None]*Dv)**2).sum(1); hit = err <= np.where(inner, p['k'], p['c2'])
        se_mc = np.sqrt(hit.mean()*(1 - hit.mean())/N)
        print(f"   bias {L:5.2f} (observed direction): coverage {hit.mean():.5f} (MC se {se_mc:.5f})  P(inner ball) {inner.mean():.5f}  P(inner and covered) {(inner & hit).mean():.5f}")

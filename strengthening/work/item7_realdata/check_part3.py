"""Independent check of part 3 (tolerance curve), 10 Dec 2026.  Own code; uses only the rule parameters printed in
the report (zero-tolerance rules) and closed forms.  usage: python -I check_part3.py part3_tolerance/curve_B.csv part3_tolerance/curve_A.csv"""
import sys, csv, numpy as np
from scipy.stats import chi2
rng = np.random.default_rng(2026121003); N = 1_000_000
P = {'B': dict(d=8, q=.211110, w=.272708, G=4.082785, r=3.038013, c=3.958173, a=3.537, t=1.316977),
     'A': dict(d=11, q=.102978, w=.315563, G=4.484260, r=3.186429, c=4.455654, a=5.972, t=1.221900)}
for name, p in P.items():
    d = p['d']; RT = np.sqrt(chi2.ppf(.95, d)); v = p['t']**2/(1 + p['t']**2); m = chi2.cdf(RT**2/(1 + p['t']**2), d)
    print(f"{name}: trusted radius {RT:.6f}  zero ratio {p['r']/RT:.6f}  outer ratio {p['c']/RT:.6f}  lower-bound ratio at zero {np.sqrt(v*chi2.ppf(1 - .05/m, d))/RT:.6f}")
    for s in (0, .2, .265, .33, .5, 3, 6.2, 12, 40):
        X = rng.standard_normal((N, d)); Y = p['q']*rng.standard_normal((N, d)); Y[:, 0] += s; D = Y - X; n2 = (D**2).sum(1)
        inner = n2 <= p['G']**2; wt = np.where(inner, p['w'], np.minimum(1, p['a']/n2))
        hit = ((X + wt[:, None]*D)**2).sum(1) <= np.where(inner, p['r'], p['c'])**2
        print(f"   bias {s:6.3f}: coverage {hit.mean():.5f}   P(small ball and covered) {(inner & hit).mean():.5f}   (MC se about {np.sqrt(.05*.95/N):.5f})")
for path in sys.argv[1:]:
    R = list(csv.DictReader(open(path))); print(path, "columns:", list(R[0].keys())[:12], "rows:", len(R))

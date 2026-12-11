"""Result 1: summary of the (d, delta) calibration grid and the whole profile of the certified d=25, 95% rule.
Reads grid_calibration.json (output of calibrate_grid.py) and uses rule_family.Quad for the profile.
Run from any directory: python profile_table.py > grid_and_profile.md"""
import json, sys
from pathlib import Path
import numpy as np
from scipy import stats
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from rule_family import Quad

G = json.load(open(HERE / 'grid_calibration.json'))
print("## (d, delta) grid: squared radius at b=0 relative to the trusted ball (n=1 units)\n")
print("| delta | d | trusted q | lower bound | calibrated kappa (margin .01) | kappa (margin .05) | radius ratio (.01) | radius ratio (.05) | lower-bound ratio | weight w (.05) | gate (.05) | min coverage (.05) |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
by = {(e['d'], e['delta'], e['margin']): e for e in G}
for delta in (0.05, 0.01, 0.001):
    for d in (5, 10, 25, 50, 100):
        a, b = by.get((d, delta, 0.01)), by.get((d, delta, 0.05))
        def f(e, k, fmt="{:.4f}"):
            return fmt.format(e['best'][k]) if e and e.get('best') else "none"
        def ratio(e):
            return "{:.4f}".format(np.sqrt(e['best']['kappa']/e['trusted'])) if e and e.get('best') else "none"
        print(f"| {delta} | {d} | {a['trusted']:.4f} | {a['lower']:.4f} | {f(a,'kappa')} | {f(b,'kappa')} | {ratio(a)} | {ratio(b)} | {np.sqrt(a['lower']/a['trusted']):.4f} | {f(b,'w','{:.3f}')} | {f(b,'gate','{:.3f}')} | {f(b,'min_cov','{:.6f}')} |")
print("\nkeys of a 'best' entry:", sorted(by[(25, 0.05, 0.05)]['best'].keys()))

# whole profile of the certified rule at d=25, 95%: (w, gate, kappa, a, c2) = (1/3, 39, 24.5, 17.66, exact .95 quantile)
d, delta = 25, 0.05
c2 = stats.chi2.ppf(1 - delta, d)
Q = Quad(d)
w, gate, kappa, a = 1/3, 39.0, 24.5, 17.66
print("\n## Whole profile of the certified rule at d=25, 95% (never larger than the trusted ball)\n")
print("| bias length s | coverage | P(small ball) | P(small ball and covered) | median radius / trusted radius | trusted-only coverage | naive pooled-ball coverage |")
print("|---|---|---|---|---|---|---|")
rt = np.sqrt(kappa/c2)
for s in (0, 0.5, 0.664, 1, 2, 3, 4, 5, 5.449, 6, 6.356, 7, 8, 9, 10, 11.74, 14, 18):
    small_cov, outer_cov = Q.parts(s, w, gate, kappa, a, c2)
    ps = Q.p_small(s, gate)
    med = rt if ps > 0.5 else 1.0
    # naive pooled: centre (X+Y)/2, squared radius q/2 -> 2||centre-theta||^2 ~ ncx2(d, s^2/2)
    naive = stats.ncx2.cdf(c2, d, max(s*s/2, 1e-14))
    print(f"| {s:g} | {small_cov+outer_cov:.6f} | {ps:.6f} | {small_cov:.6f} | {med:.4f} | {1-delta:.2f} | {naive:.6f} |")

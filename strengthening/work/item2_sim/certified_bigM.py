"""Check: does the suite's 'gated_stein_certified' reproduce the quadrature of ../item1_rule/rule_family.py when given
many draws?
Runs Study 1A, d = 25, 95%, for the given c on `chunks` fresh chunks of 100,000 draws each (chunk indices from 1000,
so none coincides with a production chunk) and prints coverage, P(small) and P(small and covered).
usage: python -I certified_bigM.py CODEDIR c chunks"""
import sys, math
codedir, c, chunks = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
sys.path.insert(0, codedir)
import numpy as np, design, studies
from scipy.stats import chi2
cfg = next(x for x in design.configurations(False) if x['part'] == '1A' and x['d'] == 25 and abs(x['L'] + math.log(.05)) < 1e-9 and abs(x['c'] - c) < 1e-12)
q = chi2.isf(.05, 25); n = cov = small = both = tr = 0
for k in range(chunks):
    rv = studies.simulate(cfg, 624008, 1000 + k, 0, 100000)
    r2, e2 = np.asarray(rv['gated_stein_certified']); t = np.asarray(rv['trusted'])
    s = r2 < q - 1e-9
    n += r2.size; cov += (e2 <= r2).sum(); small += s.sum(); both += (s & (e2 <= r2)).sum(); tr += (t[1] <= t[0]).sum()
se = lambda p: (p*(1-p)/n)**.5
print(f"c = {c} (bias length {c*math.sqrt(cfg['L']/cfg['n']):.4f}), n = {cfg['n']}, draws = {n}")
for name, v in (('trusted coverage', tr), ('certified coverage', cov), ('P(small)', small), ('P(small and covered)', both)):
    print(f"  {name}: {v/n:.5f} +- {se(v/n):.5f}")

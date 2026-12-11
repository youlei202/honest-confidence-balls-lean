"""Spot check on Study 2A: on fresh draws, compare two summaries of the comparators' squared radius,
in units n r^2 / L:  (a) the 1-delta quantile among covered draws (the production column), and (b) the 1-delta quantile
with a missed draw counted as infinite (the definition behind the reference values of ../../check_hybrid.py: 3.202,
5.156, 1.975 on label 1 and 3.201, 5.323, 2.754 on label 2).  Uses the suite's two_aux_rules.evaluate; draws from an
independent generator (not the suite's streams).
usage: python -I spot_2A.py CODEDIR draws"""
import sys, math
sys.path.insert(0, sys.argv[1]); M = int(sys.argv[2])
import numpy as np, design
from two_aux_rules import evaluate
gamma = design.covariance(0.); ch = np.linalg.cholesky(gamma); rng = np.random.default_rng(20261210)
for delta, c in ((.05, 0.), (.05, 2.73), (.01, 3.35)):
    L = -math.log(delta)
    for label in (1, 2):
        out = {k: [] for k in ('screened_union', 'exact_pivot_hull', 'hybrid')}
        for _ in range(M//20000):
            z = rng.normal(size=(20000, 40, 3))@ch.T; z[:, 0, 3 - label] += c*math.sqrt(L)
            for k, v in evaluate(z, gamma, delta).items(): out[k].append(np.asarray(v))
        s = f"delta={delta:g} c={c:g} label={label}:"
        for k, v in out.items():
            r2, e2 = np.concatenate(v, axis=1); cov = e2 <= r2
            a = np.quantile(r2[cov], 1 - delta, method='inverted_cdf')/L
            b = np.quantile(np.where(cov, r2, np.inf), 1 - delta, method='inverted_cdf')/L
            s += f"  {k}: coverage {cov.mean():.4f}, (a) {a:.3f}, (b) {b:.3f};"
        print(s)

"""Check that the copied suite evaluates the manuscript's own methods on the manuscript's own draws:
run one batch of one Study 1A setting with a given code directory and save the 'trusted' and 'proposed' arrays.
usage: python same_draws.py CODEDIR OUT.npz d delta c"""
import sys, math
codedir, out, d, delta, c = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
sys.path.insert(0, codedir)
import numpy as np, design, studies
cfg = next(x for x in design.configurations(False) if x['part'] == '1A' and x['d'] == d and abs(x['L'] + math.log(delta)) < 1e-9 and abs(x['c'] - c) < 1e-12)
rv = studies.simulate(cfg, 624008, 0, 0, 100)
np.savez(out, trusted=rv['trusted'], proposed=rv['proposed'])
print(codedir.split('/')[-3:], 'key', design.key({k: v for k, v in cfg.items() if k not in ('finite_target_radius2', 'tolerance_fraction', 'vague_variance')}), 'methods', sorted(rv.keys()))

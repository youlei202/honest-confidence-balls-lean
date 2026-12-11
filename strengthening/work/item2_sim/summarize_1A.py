"""Summary of the Study 1A production run (results/prod_1A_v2): for each (delta, d) and method, the coverage at
zero bias, the smallest coverage over the bias grid (with its location and 95% Clopper-Pearson lower limit), and at
zero bias the probability of a ball strictly smaller than the trusted one and of 'covered and strictly smaller'.
Reads the JSON outputs only (python -I)."""
import json, glob, math, sys, collections
folder = sys.argv[1]
rows = collections.defaultdict(dict)
for f in glob.glob(folder + '/1A-*.json'):
    j = json.load(open(f)); c = j['config']
    rows[(round(math.exp(-c['L']), 6), c['d'])][c['c']] = j
order = ['trusted', 'proposed', 'gated_stein', 'gated_stein_certified', 'gated_fallback', 'stein_sphere', 'test_then_pool', 'bias_tolerance', 'robust_map_50', 'robust_map_80', 'pooled_zero']
print(f"settings found: {sum(len(v) for v in rows.values())}")
print("| delta | d | method | coverage at zero bias | smallest coverage on the grid (at c; 95% lower limit) | P(strictly smaller) at zero | P(covered and strictly smaller) at zero | median-type radius ratio at zero* |")
print("|---|---|---|---|---|---|---|---|")
for (delta, d) in sorted(rows, key=lambda k: (-k[0], k[1])):
    R = rows[(delta, d)]; cs = sorted(R)
    j0 = R[cs[0]]
    for m in order:
        if m not in j0['methods'] or not isinstance(j0['methods'][m].get('coverage'), dict): continue
        cov = [(R[c]['methods'][m]['coverage']['rate'], c, R[c]['methods'][m]['coverage']['ci95'][0]) for c in cs]
        mn = min(cov)
        v0 = j0['methods'][m]
        q = v0.get('covered_q_conf_radius2'); tr = j0['methods']['trusted'].get('covered_q_conf_radius2')
        ratio = math.sqrt(q/tr) if q and tr else float('nan')
        cs_ = v0.get('covered_and_smaller', {}).get('rate', float('nan'))
        print(f"| {delta:g} | {d} | {m} | {v0['coverage']['rate']:.4f} | {mn[0]:.4f} (c = {mn[1]:g}; {mn[2]:.4f}) | {v0['p_small']['rate']:.4f} | {cs_:.4f} | {ratio:.4f} |")
print("\n* square root of (the 1-delta quantile of the squared radius among covered draws) over the trusted squared radius, at zero bias.")

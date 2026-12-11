"""Summary of the Study 2A production run (results/prod_2A): for each (delta, d, nominal label) and method,
the smallest coverage over the bias grid (with its location and 95% Clopper-Pearson lower limit) and the radius ratio
to the trusted ball at the smallest bias, at the bias nearest the label's contact value, and at the largest bias,
together with the range of that ratio over the grid.
Radius ratio = square root of (the 1-delta quantile of the squared radius among covered draws) over the trusted one.
Reads the JSON outputs only.  usage: python -I summarize_2A.py <results folder>"""
import json, glob, math, sys, collections
folder = sys.argv[1]
CONTACT = {1: 3.14935337, 2: 2.91066821}
rows = collections.defaultdict(dict)
for f in glob.glob(folder + '/2A-*.json'):
    j = json.load(open(f)); c = j['config']
    rows[(round(math.exp(-c['L']), 6), c['d'], c['label'])][c['c']] = j
order = ['trusted', 'proposed', 'joint_only', 'screened_union', 'exact_pivot_hull', 'hybrid', 'revealed_face_only',
         'revealed_pair_matched', 'revealed_gls']
print(f"settings found: {sum(len(v) for v in rows.values())} of 612")
print("| delta | d | label | bias values done | method | smallest coverage (at c; 95% lower limit) | ratio at smallest c | ratio near contact | ratio at largest c | ratio range over the grid |")
print("|---|---|---|---|---|---|---|---|---|---|")
for key in sorted(rows, key=lambda k: (-k[0], k[1], k[2])):
    delta, d, label = key; R = rows[key]; cs = sorted(R)
    near = min(cs, key=lambda c: abs(c - CONTACT[label]))
    def ratio(c, m):
        q = R[c]['methods'][m].get('covered_q_conf_radius2'); tr = R[c]['methods']['trusted'].get('covered_q_conf_radius2')
        return math.sqrt(q/tr) if q and tr else float('nan')
    for m in order:
        if m not in R[cs[0]]['methods']: continue
        cov = [(R[c]['methods'][m]['coverage']['rate'], c, R[c]['methods'][m]['coverage']['ci95'][0]) for c in cs]
        mn = min(cov); rr = [ratio(c, m) for c in cs]
        print(f"| {delta:g} | {d} | {label} | {len(cs)} ({cs[0]:g}–{cs[-1]:g}) | {m} | {mn[0]:.4f} (c = {mn[1]:g}; {mn[2]:.4f}) | "
              f"{ratio(cs[0], m):.3f} | {ratio(near, m):.3f} (c = {near:g}) | {ratio(cs[-1], m):.3f} | {min(rr):.3f}–{max(rr):.3f} |")

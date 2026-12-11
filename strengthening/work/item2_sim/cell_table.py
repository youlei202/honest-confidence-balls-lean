"""One row per (setting, method) from the per-setting JSON output of a production run: coverage count and
denominator, count of draws covered and strictly smaller than the trusted ball, the 1-delta quantile of the squared
radius among covered draws, and the median of n r^2 / L.  usage: python -I cell_table.py <results folder> <part> <out.csv>"""
import json, glob, math, sys, csv
folder, part, out = sys.argv[1:4]
rows = []
for f in sorted(glob.glob(f"{folder}/{part}-*.json")):
    j = json.load(open(f)); c = j['config']
    for m, v in j['methods'].items():
        if not isinstance(v, dict) or 'coverage' not in v: continue
        rows.append([round(math.exp(-c['L']), 6), c['d'], c.get('label', ''), c['c'], c['M'], m, v['coverage']['count'], v['coverage']['total'],
                     v.get('covered_and_smaller', {}).get('count', ''), v.get('covered_q_conf_radius2', ''), v.get('radius_L', {}).get('median', '')])
rows.sort(key=lambda r: (-r[0], r[1], str(r[2]), r[3], r[5]))
with open(out, 'w', newline='') as h:
    w = csv.writer(h); w.writerow(['delta', 'd', 'label', 'c', 'draws', 'method', 'covered', 'total', 'covered_and_strictly_smaller', 'covered_quantile_radius2', 'median_n_r2_over_L']); w.writerows(rows)
print(len(rows), 'rows ->', out)

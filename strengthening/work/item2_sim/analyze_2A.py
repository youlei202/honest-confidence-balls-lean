"""Cross-cutting checks on the Study 2A production output (JSON only).  usage: python -I analyze_2A.py <folder>
1. coverage: smallest value per method and level, number of cells whose 95% upper limit is below the level;
2. hybrid against the manuscript's rule: cell-by-cell ratio of covered-quantile radii, and of medians;
3. any method larger than the trusted ball somewhere;
4. the reference rows (d = 40), in units of n r^2 / L, for comparison with the independent check scripts ../../check_hull.py
   and ../../check_hybrid.py;
5. probability of a ball strictly smaller than the trusted one and covered."""
import json, glob, math, sys, collections
folder = sys.argv[1]
J = [json.load(open(f)) for f in glob.glob(folder + '/2A-*.json')]
key = lambda j: (round(math.exp(-j['config']['L']), 6), j['config']['d'], j['config']['label'], j['config']['c'])
J.sort(key=lambda j: (-key(j)[0],) + key(j)[1:])
meth = ['trusted', 'proposed', 'joint_only', 'screened_union', 'exact_pivot_hull', 'hybrid', 'revealed_face_only', 'revealed_pair_matched', 'revealed_gls']
print("1. coverage by level")
for delta in (.05, .01):
    S = [j for j in J if key(j)[0] == delta]
    for m in meth:
        cov = [(j['methods'][m]['coverage']['rate'], key(j)[1:]) for j in S]
        below = sum(j['methods'][m]['coverage']['ci95'][1] < 1 - delta for j in S)
        mean = sum(c for c, _ in cov)/len(cov)
        print(f"  delta={delta:g} {m:22s} cells={len(S)} min={min(cov)[0]:.4f} at (d,label,c)={min(cov)[1]} mean={mean:.5f} cells with upper limit below level: {below}")
print("2. hybrid / proposed, covered-quantile radius ratio and median radius ratio")
for delta in (.05, .01):
    for d in (20, 40, 80):
        S = [j for j in J if key(j)[0] == delta and key(j)[1] == d]
        r = [math.sqrt(j['methods']['hybrid']['covered_q_conf_radius2']/j['methods']['proposed']['covered_q_conf_radius2']) for j in S]
        rm = [math.sqrt(j['methods']['hybrid']['radius_L']['median']/j['methods']['proposed']['radius_L']['median']) for j in S]
        worst = max(zip(r, [key(j)[2:] for j in S]))
        print(f"  delta={delta:g} d={d}: quantile ratio {min(r):.3f}-{max(r):.3f} (cells above 1: {sum(x > 1 for x in r)} of {len(r)}; largest at label,c={worst[1]}); median ratio {min(rm):.3f}-{max(rm):.3f} (above 1: {sum(x > 1 for x in rm)})")
print("3. cells where a method's covered-quantile radius exceeds the trusted one")
for m in meth[1:]:
    ex = [(math.sqrt(j['methods'][m]['covered_q_conf_radius2']/j['methods']['trusted']['covered_q_conf_radius2']), key(j)) for j in J]
    big = [e for e in ex if e[0] > 1 + 1e-12]
    print(f"  {m:22s} {len(big)} of {len(ex)}" + (f"; largest {max(big)[0]:.3f} at {max(big)[1]}; by (delta,d): {dict(collections.Counter((k[0], k[1]) for _, k in big))}" if big else ""))
print("4. decisive rows, n r^2 / L at the 1-delta covered quantile (d = 40)")
for delta, c in ((.05, 0.), (.05, 2.73), (.01, 3.35)):
    for label in (1, 2):
        j = [x for x in J if key(x) == (delta, 40, label, c)]
        if not j: print("  missing", delta, c, label); continue
        j = j[0]; L = j['config']['L']
        print(f"  delta={delta:g} c={c:g} label={label}: " + ", ".join(f"{m}={j['methods'][m]['covered_q_conf_radius2']/L:.3f}" for m in ('trusted', 'proposed', 'screened_union', 'exact_pivot_hull', 'hybrid', 'revealed_pair_matched')))
print("5. P(covered and strictly smaller than trusted): smallest over the grid")
for delta in (.05, .01):
    S = [j for j in J if key(j)[0] == delta]
    for m in ('proposed', 'joint_only', 'screened_union', 'exact_pivot_hull', 'hybrid'):
        v = [(j['methods'][m]['covered_and_smaller']['rate'], key(j)[1:]) for j in S]
        print(f"  delta={delta:g} {m:18s} min={min(v)[0]:.4f} at {min(v)[1]}  max={max(v)[0]:.4f}")
print("flags present:", sorted(k for k in J[0]['methods'] if k not in meth), "| other keys of a method:", sorted(J[0]['methods']['proposed'].keys()))

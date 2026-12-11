"""Shared input for the real-data experiments (10 Dec 2026): one row per trusted wave of the vaccine-uptake data.
Trusted = the probability panel (11 national waves).  Auxiliary A, B = the two large surveys, each at the national wave whose
field period ends nearest the trusted wave's.  Benchmark = the administrative series at each end date (scenario of no
benchmark error), plus the +-5% and +-10% scenarios at the trusted date.
Alignment of an auxiliary wave to the trusted date uses benchmark *differences* only:
    aux_aligned = aux_est - (benchmark at aux date - benchmark at trusted date).
usage: python -I prepare_vaccine.py all_polls.csv out.csv"""
import sys, csv, io, datetime as dt
polls, out = sys.argv[1:3]
P = list(csv.DictReader(io.StringIO(open(polls, encoding='utf-8', errors='replace').read())))
f = lambda x: float(x) if x not in ('', 'NA') else float('nan')
D = dt.date.fromisoformat
us = [r for r in P if r['pop'] == 'US']
by = lambda mode, s: {r['end_date']: r for r in us if r['mode'] == mode and f(r['pct_error']) == s}
T0 = by('ipsos_axios', 0.0); rows = []
aux = {m: by(m, 0.0) for m in ('facebook', 'household_pulse')}
for e in sorted(T0):
    t = T0[e]; row = dict(wave_end=e, trusted_est=f(t['pct_vaccinated']), trusted_se=f(t['pct_vaccinated_se']), trusted_n=f(t['n']),
                          trusted_deff=f(t.get('deff', 'NA')), bench=f(t['pct_pop_vaccinated']))
    for s in (-.1, -.05, .05, .1): row[f'bench_scen_{s:+.2f}'] = f(by('ipsos_axios', s)[e]['pct_pop_vaccinated'])
    for m, tag in (('facebook', 'A'), ('household_pulse', 'B')):
        k = min(aux[m], key=lambda x: abs((D(x) - D(e)).days)); r = aux[m][k]
        est, b = f(r['pct_vaccinated']), f(r['pct_pop_vaccinated'])
        row.update({f'aux{tag}_end': k, f'aux{tag}_gap_days': (D(k) - D(e)).days, f'aux{tag}_est': est, f'aux{tag}_se': f(r['pct_vaccinated_se']),
                    f'aux{tag}_n': f(r['n']), f'aux{tag}_bench_own_date': b, f'aux{tag}_aligned': est - (b - row['bench'])})
    rows.append(row)
with open(out, 'w', newline='') as h:
    w = csv.DictWriter(h, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
for r in rows:
    print(r['wave_end'], f"trusted {r['trusted_est']:.3f} (se {r['trusted_se']:.4f}) bench {r['bench']:.4f} | A {r['auxA_aligned']:.4f} (se {r['auxA_se']:.5f}, gap {r['auxA_gap_days']:+d}d) | B {r['auxB_aligned']:.4f} (se {r['auxB_se']:.5f}, gap {r['auxB_gap_days']:+d}d, wave {r['auxB_end']})")

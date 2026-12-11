"""Recompute all CP endpoints from original hit counts. Guard against reversed upper beta parameters."""
from experiment import *
from scipy.stats import binomtest
for f in ['coverage_single.csv','coverage_both.csv','coverage_minima.csv','gate.csv']:
    data=read(f)
    checked={}
    changed=0
    for r in data:
        k,n=int(r['hits']),int(r['draws'])
        updated=rate(k,n)
        assert all(float(r[a])==updated[a] for a in ('estimate','lower95','lower95_one_sided'))
        changed+=float(r['upper95'])!=updated['upper95']
        r.update(updated)
        if (k,n) not in checked:
            ci=binomtest(k,n).proportion_ci(confidence_level=.95,method='exact')
            np.testing.assert_allclose([r['lower95'],r['upper95']],ci,atol=1.e-11,rtol=0)
            checked[k,n]=ci
        if f=='gate.csv':
            assert (r['decision']=='pass')==(r['lower95']>=1-ALPHA)
    write(f,data)
    print(f,len(data),'rows,',len(checked),'distinct hit counts checked against scipy binomtest,',changed,'upper endpoints repaired. All lower limits and decisions unchanged.')

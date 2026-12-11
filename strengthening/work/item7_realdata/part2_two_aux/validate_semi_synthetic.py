"""Semi-synthetic audit. Compare comparator hit rates with noncentral chi-square probabilities."""
from experiment import *
from semi_synthetic import LAMBDAS,M
from scipy.stats import ncx2,binomtest
data=read('semi_synthetic_panel.csv')
assert len(data)==len(DIMS)*len(LAMBDAS)*len(RULES)==462
ix={(int(r['d']),float(r['lambda_B']),r['rule']):r for r in data}
assert len(ix)==len(data)
maxz=0
for d in DIMS:
    c=Config(d)
    b=c.raw[:,1:]-c.bench[2,:,None]
    for lam in LAMBDAS:
        for rule in RULES:
            r=ix[d,lam,rule]
            assert int(r['reps'])==M and r['panel']=='semi-synthetic'
            assert r['label_promise']==str(lam==0)
            assert float(r['p_smaller_and_covered'])<=min(float(r['coverage']),float(r['p_smaller']))
            for count,prop,interval in [('covered','coverage','coverage'),('smaller','p_smaller','smaller')]:
                k=int(r[count])
                assert float(r[prop])==k/M
                ci=binomtest(k,M).proportion_ci(.95)
                np.testing.assert_allclose([float(r[interval+'_lo95']),float(r[interval+'_hi95'])],ci,atol=1e-11,rtol=0)
            q=[float(r['ratio_p'+s]) for s in ('05','25','50','75','95','99')]
            assert q==sorted(q) and q[0]>0
            if rule==HYB:
                assert float(r['p_choose_hull'])==0
                for key in ('covered','smaller','mean_ratio','ratio_p50','p_smaller_and_covered'):
                    assert r[key]==ix[d,lam,SCREEN][key]
            if rule in (TR,CONTACT,RA,RB):
                if rule in (TR,CONTACT):
                    p=chi2.cdf(c.tr2 if rule==TR else c.contact2,d)
                else:
                    j=int(rule==RB)
                    bias=b[:,j]*(lam if j else 1)
                    noncentrality=np.dot(bias,bias)/(c.mx[j]**2*(1+c.mx[j]**2))
                    p=ncx2.cdf(c.tr2,d,noncentrality)
                err=abs(p-float(r['coverage']))
                maxz=max(maxz,err/max(1/M,math.sqrt(p*(1-p)/M)))
                assert float(r['p_smaller'])==int(rule in (RA,RB))
        s=ix[d,lam,SCREEN]
        assert abs(sum(float(s['p_screen_'+k]) for k in ('A_only','B_only','both','neither'))-1)<1e-12
print('Semi-synthetic',LEVEL,'all 462 rows, binomial intervals, decision frequencies, ratios, overlap checks passed')
print('Largest absolute deviation from exact comparator coverage in MC SE units, with MC SE floored at 1/M',maxz)
assert maxz<5
print('PASS')

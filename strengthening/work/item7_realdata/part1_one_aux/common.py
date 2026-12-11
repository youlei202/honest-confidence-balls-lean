"""Shared data selection, weighted chi-square calculations and fixed design."""
import csv, hashlib, io, os, sys
from pathlib import Path
import numpy as np
from scipy import special, stats, optimize

HERE=Path(__file__).resolve().parent
DATA=HERE.parent/'prepared/vaccine_waves.csv'
SHA='432cdeefa85bf145e0452e72f286c19c9c9f07b641de2b64646352d9098761d6'
CONFIGS=['A_all','B_all','A_early','B_early']
LEVELS=(95,99)
SCENARIOS=['bench_scen_-0.10','bench_scen_-0.05','bench','bench_scen_+0.05','bench_scen_+0.10']
METHODS=['trusted_exact','trusted_buffer','gated','precision_pool','test_then_pool','bias_tolerance','robust_map_50','robust_map_80']
def write(file,rows):
    assert rows
    with open(HERE/file,'w',newline='') as h:
        w=csv.DictWriter(h,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
def read(file):
    with open(HERE/file,newline='') as h: return list(csv.DictReader(h))
def load(key):
    data=DATA.read_bytes()
    assert hashlib.sha256(data).hexdigest()==SHA
    rows=list(csv.DictReader(io.StringIO(data.decode())))
    assert len({r['wave_end'] for r in rows})==len(rows)==11
    t='aux'+key[0]
    best={}
    for r in sorted(rows,key=lambda r:(abs(int(r[t+'_gap_days'])),r['wave_end'])):
        best.setdefault(r[t+'_end'],r)
    assert len(best)==(11 if t=='auxA' else 8)
    rr=sorted(best.values(),key=lambda r:r['wave_end'])
    if key.endswith('early'):rr=[r for r in rr if r['wave_end']<='2021-03-08']
    d=len(rr)
    assert d==[11,8,7,4][CONFIGS.index(key)]
    col=lambda k:np.array([float(r[k]) for r in rr])
    se=col('trusted_se')
    ratio=col(t+'_se')/se
    assert np.all((ratio>0)&(ratio<1))
    x=col('trusted_est')/se
    y=col(t+'_aligned')/se
    assert np.allclose(y*se,col(t+'_est')-col(t+'_bench_own_date')+col('bench'),atol=1e-14,rtol=0)
    return rr,se,ratio,x,y
def levels(level):
    # design targets: nominal, joint, finite-s calibration, outer and buffered baseline
    return (.95,.953,.954,.955) if level==95 else (.99,.9914,.9916,.992)
def params(key,level):
    p,=[r for r in read('calibration.csv') if r['config']==key and int(r['level'])==level]
    return {k:float(v) for k,v in p.items() if k!='config'}
class WChi:
    """Positive gamma expansion of sum of independent v_i * chi^2_1.
    Truncate with an upper bound using unallocated mass (floating point)."""
    def __init__(self,v):
        self.v=np.array(v)
        self.beta=self.v.min()
        assert self.beta>0
        c=1-self.beta/self.v
        weights=[np.prod(np.sqrt(1-c))]
        coeff=[]
        power=c.copy()
        for j in range(1,2500):
            coeff.append(.5*np.sum(power))
            weights.append(np.dot(coeff,weights[::-1])/j)
            power*=c
            if j%8==0 and sum(weights)>1-2e-14:break
        self.w=np.array(weights)
        self.rem=max(0.,1-self.w.sum())
        assert self.rem<2e-12 and abs(self.w.sum()-1)<2e-12
        self.df=len(v)+2*np.arange(len(self.w))
    def cdf(self,x):
        return special.gammainc(self.df*.5,x/(2*self.beta)) @ self.w
    def ppf(self,p):
        return optimize.brentq(lambda x:self.cdf(x)-p,0,stats.chi2.ppf(p,len(self.v))*max(self.v)*1.01,xtol=1e-13)
def lower(ratio,level):
    # Gaussian two-prior inequality. k multiplies diag(1+ratio^2) in the alternative prior on b.
    d=len(ratio)
    p=level/100
    q=stats.chi2.ppf(p,d)
    v=1+ratio**2
    null=WChi(1-1/v)
    def root(k):
        alt=WChi(1-1/((1+k)*v))
        def excess(x):
            f0=min(1.,null.cdf(x)+null.rem)
            if f0<=p: return 1.
            c=stats.chi2.ppf(p/f0,d)
            return stats.chi2.cdf(c/(1+k),d)*max(0.,1-alt.cdf(x)-alt.rem)-(1-p)
        return optimize.brentq(excess,0,q,xtol=5e-13)
    ks=np.geomspace(.01,20,70)
    vals=[root(k) for k in ks]
    i=np.argmax(vals)
    assert 0<i<len(ks)-1
    sol=optimize.minimize_scalar(lambda z:-root(z),bounds=(ks[i-1],ks[i+1]),method='bounded',options={'xatol':1e-9})
    k=sol.x
    x=-sol.fun
    return dict(prior_k=k,lower_sq=x,lower_ratio=np.sqrt(x/q),lower_tail_check=stats.chi2.cdf(stats.chi2.ppf(p/min(1.,null.cdf(x)+null.rem),d)/(1+k),d)*(1-WChi(1-1/((1+k)*v)).cdf(x)))

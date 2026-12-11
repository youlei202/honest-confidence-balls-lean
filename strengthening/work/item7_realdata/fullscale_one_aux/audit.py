"""Checks on both experiment paths, independent from the rendering and aggregation."""
from pathlib import Path
import sys,platform
sys.path.insert(0,str(Path(__file__).resolve().parent))
from measure import *
from calibration import WChi
import scipy
from scipy.stats import f as fdist
from scipy.integrate import quad
from collections import Counter

def same(a,b,tol=5.e-11):
    np.testing.assert_allclose(a,b,atol=tol,rtol=tol)
def method(rows,s,t,n,mode,m,w):
    r,=[z for z in rows if (z['source'],int(z['mult']),int(z['n']),z['covariance'],z['method'],z['world'])==(s,t,n,mode,m,w)]
    return r
def tables():
    rows=read('counts.csv')
    joined=read('paired_results.csv')
    assert len(rows)==240 and len(joined)==120
    for z in joined:
        for world,prefix in [('resample',''),('gaussian','gauss_')]:
            r=method(rows,z['source'],int(z['mult']),int(z['n']),z['covariance'],z['method'],world)
            assert all(v==z[prefix+k] for k,v in r.items() if k not in ['source','mult','n','m','B_W','covariance','method','world','eligible'])
    diffs=[];checks=[]
    for s,t in DESIGNS:
        par=calibration(s,t)
        for n in NS:
            for mode in MODES:
                for world in ['gaussian','resample']:
                    tr=method(rows,s,t,n,mode,'trusted',world)
                    N=int(tr['draws'])
                    assert N==(GAUSS if world=='gaussian' else R)
                    nt=int(tr['covered'])
                    if world=='gaussian':
                        ref=.95 if mode=='known' else fdist.cdf(Q*(n-D)/(D*(n-1)),D,n-D)
                        z=(nt/N-ref)/np.sqrt(ref*(1-ref)/N)
                        assert abs(z)<5.5,z
                        checks.append(dict(source=s,mult=t,n=n,covariance=mode,analytic_coverage=ref,simulated=nt/N,mcse=float(tr['coverage_se']),z=z))
                    for m in METHODS:
                        a=method(rows,s,t,n,mode,m,world)
                        c,j,sm,nv,up,dn=[int(a[k]) for k in ['covered','smaller_covered','smaller','reported','gained_hits','lost_hits']]
                        assert c-nt==up-dn and up<=N-nt and dn<=nt and 0<=j<=min(c,sm) and c<=nv<=N
                        same(float(a['coverage']),c/N)
                        same(float(a['joint']),j/N)
                        same(float(a['p_smaller']),sm/N)
                        same(float(a['paired_diff']),c/N-nt/N)
                        same(float(a['paired_se']),np.sqrt(max(0,(up+dn)-(c-nt)**2/N)/(N*(N-1))))
                        assert bool(int(a['flag3']))==(c/N+3*np.sqrt(c/N*(1-c/N)/N)<.95)
                        if world=='resample':assert bool(int(a['eligible']))==(nt/N>=.945)
                        assert bool(a['covered_median'])==bool(c) and bool(a['covered_p95'])==bool(c)
                        if m=='gated':
                            assert sm==int(a['inner'])
                            same(float(a['mean_ratio']),1-sm/nv*(1-par.inner_ratio))
                            for prob,col in [(.5,'covered_median'),(.95,'covered_p95')]:
                                same(float(a[col]),par.inner_ratio if j>=math.ceil(c*prob) else 1.)
                        if m=='trusted':assert sm==0 and float(a['mean_ratio'])==1
                        if m=='pool':assert sm==nv and j==c
                    if world=='resample' and int(tr['eligible']):
                        diffs.append((s,t,n,mode))
    print('Eligible',diffs)
    print('Flags by method, mode and arm',Counter((r['method'],r['covariance'],r['world']) for r in rows if r['flag3']=='1'))
    print('Worst Gaussian trusted absolute z vs chi-square or Hotelling law',max(abs(z['z']) for z in checks))
    write('gaussian_trusted_check.csv',checks)

def geometry_check(data):
    for s,values in data.items():
        names,g,y,h=values
        u=geometry(values)
        I=(g[:,None]==np.arange(D)[None,:]).astype(float)
        U=I*y[:,None]/I.mean(0)
        A=I*h[:,None]/I.mean(0)
        same(U.mean(0),u.theta);same(A.mean(0),u.eta)
        same(np.cov(U.T,ddof=0),u.T)
        same(np.cov(A.T,ddof=0),u.F)
        diff=A.mean(0)-U.mean(0)
        same(diff@np.linalg.solve(u.T,diff),u.b@u.b)
        for src,t in DESIGNS:
            if s!=src:continue
            p=calibration(s,t)
            assert p.k<Q and p.c2==Q and p.joint0>.95
            same(p.inner_ratio,np.sqrt(p.k/Q))
            test=WChi(u.lam/(t+u.lam))
            same(test.cdf(p.pool_sq),.95)
            same(p.lower_tail_check,.05)
            rect=[z for z in read('conditional_envelopes.csv') if z['source']==s and int(z['mult'])==t]
            assert float(rect[0]['s_lo'])==0 and float(rect[-1]['s_hi'])==16
            assert min(float(z['lower']) for z in rect)>.9501
            assert all(v['s_hi']==w['s_lo'] for v,w in zip(rect,rect[1:]))
            # First replicate reconstructed from the actual indices, dense contributions and sample covariances.
            dataset=int(s!='census')
            from draw import SEED
            ti=np.random.default_rng([SEED,dataset,0,0]).integers(0,u.N,size=5000,dtype=np.int32)
            ai=np.random.default_rng([SEED,dataset,0,1]).integers(0,u.N,size=100000,dtype=np.int32)
            with np.load(TEMP/f'd{dataset}_0.npz',allow_pickle=False) as cache:
                for n in NS:
                    for key,n0,arr,ix in [('trusted',n,U,ti),('raw' if s=='raw' else 'aux',n*t,A,ai)]:
                        m,cov,ok=moments(cache[key][0:1,CUTS.index(n0)],n0)
                        same(m[0],arr[ix[:n0]].mean(0))
                        same(cov[0],np.cov(arr[ix[:n0]].T))
        print(s,'dense frame moments and direct sample covariance checks passed')
if __name__=='__main__':
    print(sys.executable,platform.python_version(),np.__version__,scipy.__version__,'isolated',sys.flags.isolated,'nice',os.nice(0))
    assert os.nice(0)>=10 and os.environ['OPENBLAS_NUM_THREADS']==os.environ['OMP_NUM_THREADS']=='1'
    locked()
    geometry_check(sources())
    tables()
    print('PASS')

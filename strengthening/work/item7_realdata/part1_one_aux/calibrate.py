"""Calibrate via a one-dimensional conditional integral. Recheck separately in check_quadrature.py."""
from common import *
from scipy.special import roots_legendre
sys.path.insert(0,str(HERE.parent.parent/'item1_rule'))
from rule_family import hc_cutoff
from functools import lru_cache
@lru_cache(None)
def nodes(N):
    z,v=roots_legendre(N)
    z=z[None,:]*8
    return z,v*8*np.exp(-z*z/2)/np.sqrt(2*np.pi)
def prob(d,t):
    return special.gammainc(.5*(d-1),np.maximum(0,t)/2)
def parts(d,s,G,w,k,a,c2,N):
    z,weight=nodes(N)
    s=np.atleast_1d(s)[:,None]
    u=s-z
    edge=G-u*u
    h=(k-((1-w)*z+w*s)**2)/(1-w)**2
    inner=prob(d,np.minimum(edge,h))
    B=2*a+c2+2*s*u-s*s
    root=np.sqrt(np.maximum(0,B*B-4*(a*a+2*a*s*u)))
    outer=np.maximum(0,prob(d,(B+root)/2-u*u)-prob(d,np.maximum(G,(B-root)/2)-u*u))
    return (weight*inner).sum(1),(weight*outer).sum(1)
def calibrate(job):
    key,level=job
    _,_,r,_,_=load(key)
    d=len(r)
    p,J,H,P=levels(level)
    q=stats.chi2.ppf(p,d)
    c2=stats.chi2.ppf(P,d)
    a0=hc_cutoff(d,c2)
    a=np.floor(999*a0)/1000
    gate_dist=WChi(1+r*r)
    candidates=[]
    # grid on allocation of allowed joint failure to gate failure
    for frac in [.15,.25,.35,.45,.55,.65,.75,.85,.92,.96,.98]:
        G=gate_dist.ppf(1-frac*(1-J))
        assert G>a
        N=192
        s=np.linspace(0,10,101)
        z,weight=nodes(N)
        edge=G-(s[:,None]-z)**2
        outer=parts(d,s,G,0,0,a,c2,N)[1]
        for w in np.arange(.06,.581,.02).round(2):
            v=((1-w)*z+w*s[:,None])**2
            c_dist=WChi((1-w)**2+w*w*r*r)
            k0=c_dist.ppf(1-(1-frac)*(1-J))
            # For each s the probability is monotone in k. Work only on binding s's.
            def profile(k):
                return (weight*prob(d,np.minimum(edge,(k-v)/(1-w)**2))).sum(1)+outer
            k=k0
            for _ in range(10):
                cov=profile(k)
                i=cov.argmin()
                if cov[i]>=H-1e-9: break
                f=lambda x:float((weight*prob(d,np.minimum(edge[i],(x-v[i])/(1-w)**2))).sum()+outer[i]-H)
                k=optimize.brentq(f,k,3*q,xtol=1e-10)
            assert profile(k).min()>=H-1e-8
            candidates.append(dict(config=key,level=level,frac=frac,w=w,G=G,k_joint=k0,k_grid=k))
    best=min(candidates,key=lambda z:z['k_grid'])
    G,w=best['G'],best['w']
    # Round squared radii up, with a small guard for coarse quadrature error.
    k=float(np.ceil(100*(best['k_grid']+.025))/100)
    c_dist=WChi((1-w)**2+w*w*r*r)
    joint_lb=gate_dist.cdf(G)+c_dist.cdf(k)-1
    pool=WChi(r*r/(1+r*r)).ppf(p)
    result=dict(config=key,level=level,d=d,q=q,a0=a0,a=a,c2=c2,w=w,G=G,k=k,frac=best['frac'],k_grid=best['k_grid'],
        ratio=np.sqrt(k/q),ratio_buffer=np.sqrt(k/c2),outer_ratio=np.sqrt(c2/q),
        gate_prob0=gate_dist.cdf(G),inner_marginal0=c_dist.cdf(k),joint_lb=joint_lb,
        pool_sq=pool,**lower(r,level))
    assert joint_lb>=J-1e-10
    print(result,flush=True)
    return result,candidates
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    import multiprocessing
    with ProcessPoolExecutor(4,mp_context=multiprocessing.get_context('fork')) as ex:
        results=list(ex.map(calibrate,[(key,l) for l in LEVELS for key in CONFIGS]))
    write('calibration.csv',[r for r,c in results])
    write('calibration_search.csv',[v for r,c in results for v in c])

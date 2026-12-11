"""Capped conditional search. The functions copied below from part 1 are independent of its input."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import *
from math import sqrt,exp,pi
from scipy.special import roots_legendre
from scipy.integrate import quad
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
import multiprocessing
class WChi:
    """Positive gamma expansion of sum of independent v_i * chi^2_1.
    Truncate with an upper bound using unallocated mass (floating point)."""
    def __init__(self,v):
        self.v=np.array(v)
        self.split=None
        # The first galaxy variance is very small. Condition on its independent
        # normal and apply the positive mixture to the remaining coordinates.
        v=np.sort(self.v)
        if v[-1]>12*v[0] and v[1]>1.5*v[0]:
            z,w=special.roots_hermitenorm(48)
            self.split=WChi(v[1:])
            self.shift=v[0]*z*z
            self.prob=w/np.sqrt(2*np.pi)
            self.rem=self.split.rem
            return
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
        if self.split is not None:
            return self.split.cdf(np.maximum(0.,np.asarray(x)[...,None]-self.shift))@self.prob
        return special.gammainc(self.df*.5,np.asarray(x)[...,None]/(2*self.beta))@self.w
    def density(self,x):
        if self.split is not None:
            return self.split.density(np.asarray(x)[...,None]-self.shift)@self.prob
        return (stats.chi2.pdf(np.asarray(x)[...,None]/self.beta,self.df)@self.w)/self.beta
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
def hc_cutoff(d, c2):
    """Root a0 of (d-3) asinh(c/sqrt(a)) = c sqrt(a)  (Hwang & Casella, Theorem 3.1, equation (3.1)); needs d >= 4."""
    from scipy import optimize
    c = np.sqrt(c2)
    f = lambda a: (d - 3) * np.arcsinh(c / np.sqrt(a)) - c * np.sqrt(a)
    return optimize.brentq(f, 1e-6, 4.0 * d + 50.0)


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
def direct(s,d,G,w,k,a,c2):
    # Different integration routine, scalar z and scipy adaptive quadrature.
    # Use S as the unknown in the outer quadratic.
    def solve(z):
        u=s-z
        L=G-u*u
        inner=min(L,(k-((1-w)*z+w*s)**2)/(1-w)**2)
        C=c2+2*a-z*z
        H=a*a+2*a*s*u
        rad=(C+u*u)**2-4*H
        extra=0.
        if rad>0:
            top=(C-u*u+sqrt(rad))/2
            bot=max(L,(C-u*u-sqrt(rad))/2)
            extra=max(0,prob(d,top)-prob(d,bot))
        return (prob(d,inner)+extra)*exp(-z*z/2)/sqrt(2*pi)
    cuts=[s-sqrt(G),s+sqrt(G),(-sqrt(k)-w*s)/(1-w),(sqrt(k)-w*s)/(1-w)]
    if s:
        h=w/(1-w)
        cuts.append((k/(1-w)**2-G+s*s*(1-h*h))/(2*s*(1+h)))
    return quad(solve,-9,9,epsabs=2e-10,epsrel=2e-10,points=[v for v in cuts if -9<v<9],limit=500)[0]
def cell_lower(lo,hi,zstep,d,G,w,k,a,c2):
    # Lower envelope on a rectangle in (s,z), integrating independent S exactly by chi-square CDF.
    # The uncounted z tails, the indeterminate gate region and any uncovered cell pieces earn zero.
    grid=np.linspace(-8,8,int(np.ceil(16/zstep))+1)
    z0,z1=grid[:-1],grid[1:]
    mass=special.ndtr(z1)-special.ndtr(z0)
    out=[]
    for l,h in zip(lo[:,None],hi[:,None]):
        u0,u1=l-z1,h-z0
        Umin=np.maximum(0,np.maximum(u0,-u1))**2
        Umax=np.maximum(u0*u0,u1*u1)
        C=c2+2*a-np.maximum(z0*z0,z1*z1)
        H=a*a+2*a*np.maximum(l*u1,h*u1)
        U=np.where(H>=0,Umin,Umax)
        rad=np.sqrt(np.maximum(0,(C+U)**2-4*H))
        bot=np.maximum(G-Umin,(C-U-rad)/2)
        top=(C-U+rad)/2
        inner=np.minimum(G-Umax,(k-np.maximum(((1-w)*z0+w*l)**2,((1-w)*z1+w*h)**2))/(1-w)**2)
        out.append(mass@(prob(d,inner)+np.maximum(0,prob(d,top)-prob(d,bot))))
    return np.array(out)
# J is integrated at the actual unequal variances. Resolve nonintersecting sphere slices at large s.
class Joint:
    def __init__(self,r,N):
        v=WChi(r*r)
        top=max(r)*sqrt(stats.chi2.isf(1.e-15,len(r)))
        g,weights=roots_legendre(N)
        s=(1+g)*top/2
        f=v.density(s*s)*2*s
        self.d=len(r)
        self.s=s
        self.g=g
        self.w=weights
        self.ws=f*weights*top/2
        assert abs(self.ws.sum()-1)<1e-10,self.ws.sum()
    def value(self,G,w,k):
        s,g=self.s,self.g
        h=w/(1-w)
        L=np.maximum(s-sqrt(G),-h*s-sqrt(k)/(1-w))
        R=np.maximum(L,np.minimum(s+sqrt(G),-h*s+sqrt(k)/(1-w)))
        M=np.clip((k/(1-w)**2-G+s*s*(1-h*h))/(2*s*(1+h)),L,R)
        def term(l,r):
            z=(l+r)[:,None]/2+(r-l)[:,None]/2*g
            cap=np.minimum(G-(s[:,None]-z)**2,k/(1-w)**2-(z+h*s[:,None])**2)
            return (np.exp(-.5*z*z)/sqrt(2*pi)*prob(self.d,cap)@self.w)*(r-l)/2
        return float((term(L,M)+term(M,R))@self.ws)

def constants(src):
    D=DIMS[src]
    Q=cap(D)
    A0=hc_cutoff(D,Q)
    A=float(np.floor(999*A0)/1000)
    return D,Q,A0,A
HH=.9508
JJ=.9504
def search(design):
    source,mult=design
    D,Q,A0,A=constants(source)
    r=np.array([float(z['r'+str(mult)]) for z in read('coordinates.csv') if z['source']==source])
    gt=WChi(1+r*r)
    jfn=Joint(r,86)
    candidates=[]
    s=np.arange(0,13.001,.06)
    N=256
    z,weight=nodes(N)
    for gp in [.95055,.951,.952,.954,.957,.96,.963,.966,.97,.974,.978,.982,.986,.99,.994,.997,.999]:
        G=gt.ppf(gp)
        assert G>A
        edge=G-(s[:,None]-z)**2
        outer=parts(D,s,G,0,0,A,Q,N)[1]
        for w in np.arange(.02,.531,.01).round(2):
            v=((1-w)*z+w*s[:,None])**2
            def profile(k):
                return (weight*prob(D,np.minimum(edge,(k-v)/(1-w)**2))).sum(1)+outer
            # Start at a necessary zero-bias condition based on the inner marginal.
            low=WChi((1-w)**2+w*w*r*r).ppf(JJ)
            if low>=Q:continue
            k=low
            for it in range(10):
                cov=profile(k)
                i=cov.argmin()
                if cov[i]>=HH-1e-9:break
                f=lambda x:float((weight*prob(D,np.minimum(edge[i],(x-v[i])/(1-w)**2))).sum()+outer[i]-HH)
                if f(Q)<0:
                    k=Q
                    break
                k=optimize.brentq(f,k,Q,xtol=2e-9)
            if k>=Q:continue
            assert profile(k).min()>=HH-1e-8
            kc=k
            fj=lambda x:jfn.value(G,w,x)-JJ
            if fj(k)<0:
                if fj(Q)<0:continue
                k=optimize.brentq(fj,k,Q,xtol=2.e-8)
            candidates.append(dict(source=source,mult=mult,gate_probability=gp,w=w,G=G,k_coverage_or_marginal=kc,k_required=k))
    best=min(candidates,key=lambda v:v['k_required'])
    G,w=best['G'],best['w']
    k=float(np.ceil((best['k_required']+.012)*100)/100)
    assert k<Q
    j1,j2=[Joint(r,n).value(G,w,k) for n in (384,768)]
    assert abs(j1-j2)<1e-7 and j2>JJ-1.e-6
    grid=np.arange(0,20.001,.025)
    inn,out=parts(D,grid,G,w,k,A,Q,1536)
    tot=inn+out
    i=tot.argmin()
    check=lambda x:direct(x,D,G,w,k,A,Q)
    sol=optimize.minimize_scalar(check,bounds=(grid[i]-.08,grid[i]+.08),method='bounded',options={'xatol':1e-8})
    val=sum(v[0] for v in parts(D,sol.x,G,w,k,A,Q,4096))
    assert abs(val-sol.fun)<2e-6 and sol.fun>.9501
    record=dict(source=source,mult=mult,d=D,q=Q,c2=Q,a=A,a0=A0,G=G,w=w,k=k,inner_ratio=sqrt(k/Q),
             gate0=gt.cdf(G),joint0=j2,joint384=j1,compact_min=sol.fun,at_s=sol.x,gauss4096=val,
             tail_infimum=.95,pool_sq=WChi(r*r/(1+r*r)).ppf(.95),**lower(r,95))
    print(record,flush=True)
    return record,candidates,[dict(source=source,mult=mult,s=x,inner_covered=y,outer_covered=z,total=y+z) for x,y,z in zip(grid,inn,out)]
if __name__=='__main__':
    print('d, cap, a0, a',[constants(s) for s in SOURCES],'grid targets',HH,JJ,'nice',os.nice(0),flush=True)
    with ProcessPoolExecutor(4,mp_context=multiprocessing.get_context('fork')) as pool:
        res=list(pool.map(search,DESIGNS))
    write('calibration.csv',[r[0] for r in res])
    write('search.csv',[z for r in res for z in r[1]])
    write('conditional_quadrature.csv',[z for r in res for z in r[2]])

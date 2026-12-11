"""The common gated rule and comparators, in trusted SE units. Raw radii, never capped."""
from common import *
from scipy.interpolate import CubicSpline
from scipy.special import expit
from scipy.optimize import elementwise
sys.path.insert(0,str(HERE.parent.parent/'item2_sim'))
from single_rules import MIXTURE_WEIGHTS,VAGUE_VARIANCE,TOLERANCE_FRACTION,mixture_rule,sensitivity_radius

def sq(x):
    return np.einsum('ij,ij->i',x,x)

class Mix:
    """Generalise single_rules to equalised informative variance v and vague variance 9.
    Tabulate posterior squared radius versus squared difference t. Validate on midpoints."""
    def __init__(self,d,v,pi,level):
        self.d=d
        self.pi=pi
        self.level=level
        self.A=1/(1+v)
        self.B=1/(1+VAGUE_VARIANCE)
        self.log0=np.log(pi/(1-pi))+.5*d*np.log((1+VAGUE_VARIANCE)/(1+v))
        self.rate=.5*(self.A-self.B)
        self.q=stats.chi2.ppf(level/100,d)
        self.end=(self.log0+42)/self.rate
        # Refine geometrically around the transition p = level. A uniform grid
        # misses a very steep quantile change when components are separated.
        star=(self.log0-special.logit(level/100))/self.rate
        gap=np.geomspace(1e-10,2,1350)
        t=np.linspace(0,self.end,int(np.ceil(self.end/.006))+1)
        if 0<star<self.end:
            t=np.unique(np.r_[t,star,star+gap,star-gap[gap<star]])
        self.step=float(np.max(np.diff(t)))
        y=self.exact(t)
        self.spline=CubicSpline(t,y)
        mid=(t[1:]+t[:-1])/2
        self.err=float(np.max(np.abs(self.residual(self.radius(mid),mid))))
        assert self.err<2.e-9,(d,level,pi,self.err,mid[np.argmax(abs(self.residual(self.radius(mid),mid)))])
        assert np.all(self.radius(mid)>0)
    def prob(self,t):
        return expit(self.log0-self.rate*t)
    def weight(self,t):
        return self.B+(self.A-self.B)*self.prob(t)
    def radius(self,t):
        return np.where(t>self.end,(1-self.B)*self.q,self.spline(np.minimum(t,self.end)))
    def components(self,t):
        p=self.prob(t)
        gap2=t*(self.A-self.B)**2
        return p,gap2*(1-p)**2/(1-self.A),gap2*p*p/(1-self.B)
    def residual(self,x,t):
        return self._residual(x,*self.components(t))
    def _residual(self,x,p,l1,l2):
        return (p*stats.ncx2.sf(x/(1-self.A),self.d,l1)
              +(1-p)*stats.ncx2.sf(x/(1-self.B),self.d,l2)-(1-self.level/100))
    def exact(self,t):
        p,l1,l2=self.components(t)
        hi=1.001*np.maximum((1-self.A)*(np.sqrt(self.q)+np.sqrt(l1))**2,
                           (1-self.B)*(np.sqrt(self.q)+np.sqrt(l2))**2)
        res=elementwise.find_root(self._residual,(np.zeros_like(t),hi),args=(p,l1,l2),
                    tolerances=dict(xatol=1e-11,xrtol=1e-13,fatol=0.,frtol=0.))
        assert np.all(res.success)
        return res.x

class Design:
    def __init__(self,key):
        self.key=key
        self.rows,self.se,self.r,self.x,self.y=load(key)
        self.d=len(self.r)
        self.v=self.r.max()**2
        self.add=np.sqrt(np.maximum(0,self.v-self.r**2))
        self.w_eq=1/(1+self.v)
        self.w=1/(1+self.r**2)
        self.par={level:params(key,level) for level in LEVELS}
        self.sens={}
        self.mix={}
        for level,P in self.par.items():
            v0=self.v/(1+self.v)
            self.sens[level]=v0*stats.ncx2.ppf(level/100,self.d,(self.w_eq*TOLERANCE_FRACTION)**2*P['q']/v0)
            for name,pi in MIXTURE_WEIGHTS:
                m=Mix(self.d,self.v,pi,level)
                self.mix[level,name]=m
                print('interpolation',key,level,name,'max absolute posterior-tail error at grid midpoints',m.err,flush=True)
    def batch(self,x,y,extra):
        # x,y below are already deviations from truth. extra independent N(0,I).
        f=y-x
        e=f+extra*self.add
        t=sq(f)
        te=sq(e)
        tx=sq(x)
        pool=sq(x+self.w*f)
        stat=np.einsum('ij,j,ij->i',f,self.w,f)
        eq=sq(x+self.w_eq*e)
        xe=np.einsum('ij,ij->i',x,e)
        xf=np.einsum('ij,ij->i',x,f)
        for level,P in self.par.items():
            q=P['q']
            gate=t<=P['G']
            omega=np.where(gate,P['w'],P['a']/np.maximum(P['a'],t))
            yield level,'trusted_exact',tx,q
            yield level,'trusted_buffer',tx,P['c2']
            yield level,'gated',tx+omega*(2*xf+omega*t),np.where(gate,P['k'],P['c2'])
            yield level,'precision_pool',pool,P['pool_sq']
            selected=stat<=q
            yield level,'test_then_pool',np.where(selected,pool,tx),np.where(selected,P['pool_sq'],q)
            yield level,'bias_tolerance',eq,self.sens[level]
            for name,_ in MIXTURE_WEIGHTS:
                m=self.mix[level,name]
                w=m.weight(te)
                yield level,name,tx+w*(2*xe+w*te),m.radius(te)

def transfer_test():
    # Same settings as the supplied single_rules code when informative variance is one.
    t=np.linspace(0,146,521)
    for lev in LEVELS:
        L=-np.log(1-lev/100)
        for d in [4,7,8,11]:
            for name,pi in MIXTURE_WEIGHTS:
                m=Mix(d,1.,pi,lev)
                w,r=mixture_rule(t/2,d,L,pi)
                assert np.max(np.abs(w-m.weight(t)))<1e-12
                assert np.max(np.abs(r-m.radius(t)))<1e-8
            s=.5*stats.ncx2.ppf(lev/100,d,.5*TOLERANCE_FRACTION**2*stats.chi2.ppf(lev/100,d))
            assert abs(sensitivity_radius(d,L,TOLERANCE_FRACTION)-s)<1e-9
    print('equal-variance regression against single_rules passed')
if __name__=='__main__':transfer_test()

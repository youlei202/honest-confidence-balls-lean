"""Independent double-precision quadratures. Run with PYTHONDONTWRITEBYTECODE=1."""
import math
import numpy as np
from scipy import optimize, special, stats
from functools import lru_cache

A = 17.66
C2 = stats.chi2.ppf(.9501, 25)
@lru_cache(None)
def nodes(n):
    return np.polynomial.legendre.leggauss(n)
def gl(lo, hi, n):
    x, w = nodes(n)
    return lo+(hi-lo)*(x+1)/2, w*(hi-lo)/2

def cart(s,n=64,c2=C2):
    m=s/math.sqrt(2)
    total=np.zeros(3)
    bounds=sorted(set([-10.,10.]+[q for q in [-m-math.sqrt(39),-m+math.sqrt(39)] if -10<q<10]))
    for lo,hi in zip(bounds,bounds[1:]):
        z,w=gl(lo,hi,n)
        w*=np.exp(-z*z/2)/math.sqrt(2*math.pi)
        v=(m+z)[:,None]
        split=np.maximum(0,39-v*v)
        for idx,(u0,u1) in enumerate([(0,split),(split,140)]):
            u,wu=gl(u0,u1,n)
            t=v*v+u
            beta=-1/3 if idx==0 else A/np.maximum(t,39)-1
            lam=(m+beta*v)**2+beta**2*u
            dens=np.exp(11*np.log(np.maximum(1e-300,u))-u/2-12*math.log(2)-special.gammaln(12))
            mass=w[:,None]*wu*dens
            total[idx]+=np.sum(mass*special.chndtr(49 if idx==0 else 2*c2,25,lam))
            if idx==0:
                total[2]+=mass.sum()
    return total
def polar(s,n=96):
    m=s/math.sqrt(2)
    v,wv=gl(-1,1,n)
    av=(1-v*v)**11
    norm=np.exp(-11.5*np.log(2)-.5*np.log(np.pi)-special.gammaln(12))
    val=0.
    for lo,hi,small in [(0,np.sqrt(39),True),(np.sqrt(39),max(m+13,16),False)]:
        r,wr=gl(lo,hi,n)
        r=r[:,None]
        beta=-1/3 if small else A/r**2-1
        lam=(m+beta*r*v)**2+(beta*r)**2*(1-v*v)
        mass=norm*wr[:,None]*r**24*np.exp(-((r-m)**2)/2-m*r*(1-v))*av*wv
        val+=np.sum(mass*stats.ncx2.cdf(49 if small else 2*C2,25,lam))
    return val

if __name__=='__main__':
    def coverage(s,n=64):
        return sum(cart(s,n)[:2])
    print('All results computed in floating point. c2',C2)
    print('s coverage small_and_cover small_gate')
    ss=np.r_[np.arange(0,12.0001,.05),15,20,30,50,100]
    for s in ss:
        b,f,g=cart(s)
        print(f'{s:.4f} {b+f:.12f} {b:.12f} {g:.12f}')
    print('Interior minimum on [0,12], bracketed from scan; comparison of quadratures and orders')
    for n in (48,64,96):
        for name,fn in [('Cartesian',coverage),('polar',polar)]:
            opt=optimize.minimize_scalar(lambda s:fn(s,n),bounds=(6,7),method='bounded',options={'xatol':1e-9})
            print(name,n,opt.x,opt.fun,flush=True)
    for n in (48,64,96):
        print('crossings',n,optimize.brentq(lambda s:cart(s,n)[0]-.95,0,3),optimize.brentq(lambda s:stats.ncx2.cdf(39,25,s*s/2)-.5,3,8))
    print('Cartesian truncation probability <=',2*stats.norm.sf(10)+stats.chi2.sf(140,24))
    print('Cartesian Z standard normal [-10,10], U chi-square(24) [0,140], v=s/sqrt(2)+Z, t=v^2+U.')
    print('Conditional CDF F_ncx2(2r^2;25,(s/sqrt(2)+beta*v)^2+beta^2*U), beta=-1/3 or a/t-1.')
    print('Polar cross-check integrates ||D|| and cos(angle(D,b)) with density proportional to r^24 (1-v^2)^11 exp(-(r-m)^2/2-m*r*(1-v)); uses scipy.stats.ncx2.cdf.')

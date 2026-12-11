import numpy as np
from scipy import stats, special
from scipy.optimize import brentq
from scipy.special import roots_legendre
import sys
sys.path.insert(0,'../../item1_rule')
from rule_family import hc_cutoff
def cdf(d,x):return special.gammainc(.5*(d-1),np.maximum(0,x)/2)
def calc(d,s,G,w,k,a,c2,N=400):
 z,weight=roots_legendre(N)
 z=z[None,:]*8
 weight=weight*8*np.exp(-z*z/2)/np.sqrt(2*np.pi)
 s=s[:,None]
 u=s-z
 l=G-u*u
 h=(k-((1-w)*z+w*s)**2)/(1-w)**2
 inner=cdf(d,np.minimum(l,h))
 b=2*a+c2+2*s*u-s*s
 root=np.sqrt(np.maximum(0,b*b-4*(a*a+2*a*s*u)))
 outer=np.maximum(0,cdf(d,(b+root)/2-u*u)-cdf(d,np.maximum(G,(b-root)/2)-u*u))
 return np.sum(weight*(inner+outer),axis=1)
if __name__=='__main__':
 for d,mr in [(11,.103),(8,.212),(7,.103),(4,.212)]:
  q=stats.chi2.ppf(.95,d)
  c2=stats.chi2.ppf(.958,d)
  a=np.floor(999*hc_cutoff(d,c2))/1000
  s=np.linspace(0,10,141)
  best=(10,)
  for p in [.955,.96,.97,.98]:
   G=stats.chi2.ppf(p,d)*(1+mr**2)
   for w in np.arange(.1,.61,.05):
    lo=((1-w)**2+w*w*mr**2)*stats.chi2.ppf(1-(p-.953),d)
    # bisection using precomputed outer
    z,weight=roots_legendre(220)
    z=z[None,:]*8
    weight=weight*8*np.exp(-z*z/2)/np.sqrt(2*np.pi)
    u=s[:,None]-z
    l=G-u*u
    v=((1-w)*z+w*s[:,None])**2
    out=calc(d,s,G,w,0,a,c2,220)
    def f(k):
     val=(weight*cdf(d,np.minimum(l,(k-v)/(1-w)**2))).sum(1)+out
     return val.min()-.954
    k=lo if f(lo)>=0 else brentq(f,lo,q*3)
    v2=calc(d,s,G,w,k,a,c2,500)
    res=(np.sqrt(k/q),k,G,w,a,c2,v2.min(),s[v2.argmin()],lo,p)
    best=min(best,res)
  print(d,best,flush=True)

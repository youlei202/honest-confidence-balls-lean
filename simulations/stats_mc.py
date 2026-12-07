"""Finite Monte Carlo metrics; rates and radius thresholds use separate events."""
from math import exp,floor
import numpy as np
from scipy.stats import beta


def binomial(k,m):
    lo=0. if k==0 else beta.ppf(.025,k,m-k+1)
    hi=1. if k==m else beta.isf(.025,k+1,m-k)
    return {'count':int(k),'total':int(m),'rate':k/m,'ci95':[float(lo),float(hi)]}


def summarize(radius2,error2,n,L,d,target,unit):
    radius2=np.asarray(radius2); error2=np.asarray(error2)
    if not (np.isfinite(radius2).all() and np.isfinite(error2).all() and (radius2>=0).all()):
        raise FloatingPointError('invalid radius or center error')
    m=len(radius2); delta=exp(-L)
    scaled=n*radius2/L
    index=min(m-1,max(0,m-1-floor(m*delta)))
    def quantiles(x):
        return dict(median=float(np.median(x)),q95=float(np.quantile(x,.95)),q99=float(np.quantile(x,.99)),
                    q_conf=float(np.partition(x,index)[index]))
    covered=error2<=radius2
    compared=scaled if unit=='L' else n*radius2/d
    return dict(coverage=binomial(int(covered.sum()),m),
                joint=binomial(int(np.count_nonzero(covered & (compared<=target))),m),
                target=float(target),target_unit=unit, radius_L=quantiles(scaled),radius_d=quantiles(n*radius2/d),
                expected_failures=m*delta,tail_resolved=m*delta>=1)


def observation(rng,d,gamma,L,c,label):
    z=rng.normal(size=(d,len(gamma)))@np.linalg.cholesky(gamma).T
    z[0,3-label]+=c*np.sqrt(L)
    return z

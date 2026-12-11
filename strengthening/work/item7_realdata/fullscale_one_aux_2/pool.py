"""Calibrate the pooled Euclidean radius anew at each pair of sample covariance estimates."""
import sys,ctypes as ct
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import *
from functools import lru_cache
@lru_cache(None)
def runtime(fine):
    lib=ct.CDLL(str(ROOT/'quantile.so'))
    lib.quantiles.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.c_double]+[ct.c_void_p]*4
    lib.quantiles.restype=ct.c_int
    xs=[];ws=[]
    intervals=[(0,.55,32),(.55,2,18),(2,9,22)] if not fine else [(0,.5,60),(.5,1.5,42),(1.5,4,34),(4,12,38)]
    for l,h,n in intervals:
        z,w=special.roots_legendre(n)
        xs.append((z+1)*(h-l)/2+l)
        ws.append(w*(h-l)/2)
    return lib,np.concatenate(xs),np.concatenate(ws),.165 if not fine else .215
def quantiles(v,fine=False):
    assert v.ndim==2 and v.shape[1] in (12,20) and np.all(v>=0)
    v=np.ascontiguousarray(v,dtype=np.float64)
    lib,x,w,gamma=runtime(fine)
    ans=np.empty(len(v))
    rc=lib.quantiles(len(v),v.shape[1],len(x),gamma,x.ctypes.data,w.ctypes.data,v.ctypes.data,ans.ctypes.data)
    if rc:raise ValueError((rc,v[rc-1]))
    return ans
if __name__=='__main__':
    from calibration import WChi
    import time
    rng=np.random.default_rng(238410)
    for D in (12,20):
        v=rng.lognormal(0,.32,(100000,D))
        t=time.monotonic()
        q=quantiles(v)
        print('100000 quantiles seconds',time.monotonic()-t,flush=True)
        check=np.array([WChi(g).ppf(.95) for g in v[:100]])
        print('gamma expansion max absolute difference',abs(check-q[:100]).max())
        assert np.max(abs(check-q[:100]))<1e-8
        b=rng.lognormal(0,2.5,(2000,D))
        b=np.vstack([b, np.tri(D), np.ones(D)])
        old=quantiles(b)
        new=quantiles(b,True)
        print('mesh check maximum relative change',np.max(abs(old/new-1)))
        print('rank 1..',D,'maximum absolute difference',np.max(abs(old[-D-1:-1]-stats.chi2.ppf(.95,np.arange(1,D+1)))))
        assert np.max(abs(old/new-1))<1e-8
        assert np.max(abs(old[-D-1:-1]-stats.chi2.ppf(.95,np.arange(1,D+1))))<1e-8

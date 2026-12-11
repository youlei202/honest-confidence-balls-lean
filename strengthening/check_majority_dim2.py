"""Majority formula D_J = 1/sqrt(1+(2q-K)_+) in target dimension 2 (check_hull.py checks dimension 1).
Deterministic reduction used in the dimension-1 check: independent equal-precision studies, unit error budget;
subset A (|A|=q) is a feasible explanation when ss_A = sum_{j in {0}+A} |z_j - mean|^2 <= 1, and then the target lies in
the ball about the subset mean with squared radius (1-ss_A)/(q+1). Worst case over configurations z of the radius of the
smallest ball enclosing the union of feasible balls; the trusted-only radius is 1."""
import numpy as np, itertools
from scipy import optimize
def balls(z,K,q):
    out=[]
    for A in itertools.combinations(range(1,K+1),q):
        v=z[[0,*A]]; m=v.mean(0); ss=((v-m)**2).sum()
        if ss<=1: out.append((m,np.sqrt((1-ss)/(q+1))))
    return out
def enclose(bs):
    if not bs: return 0.0
    C=np.array([b[0] for b in bs]); r=np.array([b[1] for b in bs])
    f=lambda x:(np.linalg.norm(C-x,axis=1)+r).max()
    x0=C.mean(0); best=f(x0)
    for start in [x0]:
        res=optimize.minimize(f,start,method='Nelder-Mead',options=dict(xatol=1e-9,fatol=1e-11,maxiter=150))
        best=min(best,res.fun)
    return best
rng=np.random.default_rng(5)
for K,q in [(3,2),(3,3),(3,1)]:
    best=0
    for rep in range(6):
        z0=rng.normal(0,.45,(K+1,2))
        if rep%3==0: z0[:,1]*=.05            # near-collinear starts as well as generic ones
        res=optimize.minimize(lambda z:-enclose(balls(z.reshape(K+1,2),K,q)),z0.ravel(),method='Nelder-Mead',
                              options=dict(xatol=1e-6,fatol=1e-9,maxiter=700))
        best=max(best,-res.fun)
    print(f"dim 2, K={K} q={q}: numerical sup radius={best:.4f}   formula={1/np.sqrt(1+max(2*q-K,0)):.4f}",flush=True)

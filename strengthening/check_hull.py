"""Independent re-implementation of the 'exact-pivot hull' ball for two auxiliary studies and of the majority formula."""
import numpy as np, itertools
from scipy import stats, optimize
G=np.array([[1,1/20,0],[1/20,1/8,1/40],[0,1/40,1/5]])
def pair(j):
    idx=[0,j]; Gi=np.linalg.inv(G[np.ix_(idx,idx)]); w=Gi.sum(1)/Gi.sum()
    a=np.zeros(3); a[0]=w[0]; a[j]=w[1]; return a, 1/Gi.sum()
a1,s1=pair(1); a2,s2=pair(2); aD=a2-a1
bco=[aD@G@a1/s1, aD@G@a2/s2]; s=[s1,s2]
def build(d,delta,tgrid):
    g=np.sqrt(1-delta); h2=stats.beta.ppf(g,.5,(d-1)/2); h=np.sqrt(h2)
    Q=[sj*stats.chi2.ppf(g,d) for sj in s]
    xs=np.linspace(-2,3,1001)
    R2=np.empty(len(tgrid)); X=np.empty(len(tgrid))
    for it,t in enumerate(tgrid):
        worst=np.zeros_like(xs)
        for j in (0,1):
            b=bco[j]; u=xs if j==0 else xs-1
            e=np.concatenate([np.linspace(0,Q[j],400),np.linspace(0,Q[j],400),np.full(161,Q[j])])
            k=np.concatenate([np.full(400,h),np.full(400,-h),np.linspace(-h,h,161)])
            disc=b*b*k**4*e*e+k*k*e*(t*t-b*b*e)
            ok=disc>=0
            y=-b*k*k*e+np.sign(k)*np.sqrt(np.where(ok,disc,0))
            ok&=(t*t-2*b*y-b*b*e)>=-1e-12
            e,y=e[ok],y[ok]
            loss=e[None,:]*(1+2*u[:,None]*b)+2*u[:,None]*y[None,:]+(u[:,None]*t)**2
            worst=np.maximum(worst,loss.max(1))
        i=worst.argmin(); R2[it]=worst[i]; X[it]=xs[i]
    return R2,X
def sim(d,delta,c,M=32768,seed=7):
    rng=np.random.default_rng(seed); L=np.log(1/delta); Lc=np.linalg.cholesky(G)
    Xd=rng.standard_normal((M,d,3))@Lc.T; Xd[:,0,2]+=c*np.sqrt(L)       # label 1 reliable, bias on source 2
    m1=Xd@a1; m2=Xd@a2; D=m2-m1; t=np.linalg.norm(D,axis=1)
    tg=np.linspace(0,t.max()*1.001,400); R2g,Xg=build(d,delta,tg)
    R2=np.interp(t,tg,R2g)*1.002; x=np.interp(t,tg,Xg)                  # slight outward rounding for interpolation
    cen=m1+x[:,None]*D; cov=(cen**2).sum(1)<=R2
    loss=np.where(cov,R2/L,np.inf)
    print(f"d={d} delta={delta} c={c}: hull coverage={cov.mean():.4f}  joint q(1-delta)={np.quantile(loss,1-delta,method='inverted_cdf'):.3f}  median={np.median(R2)/L:.3f}  trusted={stats.chi2.ppf(1-delta,d)/L:.2f}")
sim(40,.05,0); sim(40,.05,2.73); sim(40,.01,3.35); sim(25,.05,1.0)
# --- majority formula D_J = 1/sqrt(1+(2q-K)_+) in target dimension 1 (half-range of the union of feasible intervals)
def rad(z,K,q):
    lo,hi=np.inf,-np.inf
    for A in itertools.combinations(range(1,K+1),q):
        v=z[[0,*A]]; ss=((v-v.mean())**2).sum()
        if ss<=1:
            r=np.sqrt((1-ss)/(q+1)); lo=min(lo,v.mean()-r); hi=max(hi,v.mean()+r)
    return (hi-lo)/2 if hi>lo else 0.0
rng=np.random.default_rng(3)
for K,q in [(3,1),(3,2),(3,3),(5,3),(5,4),(6,4)]:
    best=0
    for _ in range(60):
        r=optimize.minimize(lambda z:-rad(z,K,q),rng.normal(0,.6,K+1),method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-10,maxiter=6000))
        best=max(best,-r.fun)
    print(f"K={K} q={q}: numerical sup radius={best:.4f}  formula={1/np.sqrt(1+max(2*q-K,0)):.4f}")

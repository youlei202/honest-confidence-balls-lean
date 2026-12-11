"""Independent check of two claims about two auxiliary studies:
(1) hybrid = smaller of (exact-pivot hull at internal error .5*delta) and (screened union at internal level .1*delta);
(2) coverage of the all-study GLS ball calibrated at zero bias.
The hull construction is the one of check_hull.py; the screened union is an independent implementation."""
import numpy as np
from scipy import stats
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
Dm=np.array([[-1,1,0],[-1,0,1]]).T; C=Dm.T@G@Dm
def screen(X,d,a):
    M=X.shape[0]; D=X[:,:,1:]-X[:,:,[0]]; zc=stats.norm.ppf(1-a/2); balls=[]
    for j in (1,2):
        k=3-j; kap=C[k-1,j-1]/C[j-1,j-1]
        W=D[:,:,k-1]-kap*D[:,:,j-1]
        stat=-np.sign(kap)*np.einsum('md,md->m',D[:,:,j-1],W)/(np.sqrt(C[j-1,j-1])*np.linalg.norm(W,axis=1))
        keep=stat<=zc
        idx=[0,j]; Gi=np.linalg.inv(G[np.ix_(idx,idx)]); w=Gi.sum(1)/Gi.sum(); sj=1/Gi.sum()
        balls.append((keep,X[:,:,idx]@w,np.sqrt(sj*stats.chi2.ppf(1-a/2,d))))
    (k1,c1,r1),(k2,c2,r2)=balls
    h=np.linalg.norm(c1-c2,axis=1)
    R=np.maximum.reduce([np.full(M,max(r1,r2)),(h+r1+r2)/2])
    t=np.clip((R-r1)/np.where(h>0,h,1),0,1)[:,None]
    cen=np.where((R<=max(r1,r2))[:,None], c1 if r1>=r2 else c2, c1+(c2-c1)*t)
    rt=np.sqrt(stats.chi2.ppf(1-a,d)*G[0,0])
    cen=np.where((k1&k2)[:,None],cen,np.where(k1[:,None],c1,np.where(k2[:,None],c2,X[:,:,0])))
    rad=np.where(k1&k2,R,np.where(k1,r1,np.where(k2,r2,rt)))
    return cen,rad**2
def hybrid(d,delta,c,rel,M=32768,seed=101):
    rng=np.random.default_rng(seed); L=np.log(1/delta); Lc=np.linalg.cholesky(G)
    X=rng.standard_normal((M,d,3))@Lc.T; X[:,0,3-rel]+=c*np.sqrt(L)      # theta=0, n=1; bias on the unreliable source
    m1=X@a1; m2=X@a2; Dv=m2-m1; t=np.linalg.norm(Dv,axis=1)
    tg=np.linspace(0,t.max()*1.001,400); R2g,Xg=build(d,.5*delta,tg)
    R2h=np.interp(t,tg,R2g)*1.002; x=np.interp(t,tg,Xg); cenh=m1+x[:,None]*Dv
    cens,R2s=screen(X,d,.1*delta)
    use_h=R2h<=R2s
    cen=np.where(use_h[:,None],cenh,cens); R2=np.where(use_h,R2h,R2s)
    cov=(cen**2).sum(1)<=R2
    q=lambda v:np.quantile(v,1-delta,method='inverted_cdf')
    jq=q(np.where(cov,R2/L,np.inf))
    covh=((cenh**2).sum(1)<=R2h).mean(); covs=((cens**2).sum(1)<=R2s).mean()
    print(f"hybrid d={d} delta={delta} c={c} label={rel}: joint q={jq:.3f}  coverage={cov.mean():.4f} (hull alone {covh:.4f}, screen alone {covs:.4f})  hull chosen {use_h.mean():.3f}")
for rel in (1,2):
    for (dl,c) in [(.05,0),(.05,2.73),(.01,3.35)]:
        hybrid(40,dl,c,rel,seed=500+10*rel+int(c*100)%7)
# ---- (2) all-study GLS ball calibrated at zero bias, d=40, delta=.05
d=40; delta=.05; L=np.log(1/delta); Gi=np.linalg.inv(G); w=Gi.sum(1)/Gi.sum(); sall=1/Gi.sum()
print("GLS weights",np.round(w,4),"s_all",round(sall,5))
for f in (2,1):
    out=[]
    for c in (0,2.2,2.73,3.149):
        lam=(w[f]*c)**2*L/sall
        out.append(stats.ncx2.cdf(stats.chi2.ppf(1-delta,d),d,max(lam,1e-12)))
    print(f"bias on source {f}: coverage at c=0,2.2,2.73,3.149:",np.round(out,4))

"""Independent check of the certificate in certificate/ and of the tail argument, by an independent floating-point
method (rule_family.Quad).  Double precision; not a certificate.
Checks: (1) every certified anchor lower bound is below the independent quadrature value, and by how much; (2) the
gate value at 11.74; (3) the conditional Stein-sphere coverage H(rho): value at 44/sqrt2, the limit (H - F) rho^2 -> K,
and monotone decrease for rho > c on a grid; (4) K's closed form; (5) f'' <= 2 phi(1) numerically at a few s.
Run from any directory: python check_certificate.py > check_certificate.log (under a minute)."""
import csv, sys
from pathlib import Path
import numpy as np
from scipy import stats, optimize, special
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from rule_family import Quad
d=25; a=17.66
q95=stats.chi2.ppf(.95,d); q9501=stats.chi2.ppf(.9501,d); qlit=37.652484
Q=Quad(d,nz=160,nS=120)
rows=list(csv.DictReader(open(HERE / 'certificate' / 'anchors.csv')))
worst=(1,None); gaps=[]
for r in rows:
    s=int(r['s_times_64'])/64; lb=int(r['lower_times_2pow32'])/2**32
    indep=Q.coverage(s,1/3,39.0,24.5,a,qlit)
    gaps.append(indep-lb)
    if indep-lb<worst[0]: worst=(indep-lb,s)
gaps=np.array(gaps)
print(f"(1) anchors: {len(rows)}; independent value minus certified lower bound: min {gaps.min():.3e} (at s={worst[1]}), max {gaps.max():.3e}, mean {gaps.mean():.3e}")
print("    all certified bounds below the independent values:", bool((gaps>0).all()), "; smallest certified anchor", min(int(r['lower_times_2pow32']) for r in rows)/2**32)
g=list(csv.DictReader(open(HERE / 'certificate' / 'grid.csv')))
sg=np.array([float(r['s']) for r in g]); lg=np.array([float(r['coverage_lower']) for r in g])
print(f"    fine grid: {len(g)} points, spacing {np.diff(sg).max():.7f}, last s {sg[-1]}, min lower {lg.min():.10f} at {sg[lg.argmin()]}")
idx=np.linspace(0,len(g)-1,61).astype(int)
gg=np.array([Q.coverage(sg[i],1/3,39.0,24.5,a,qlit)-lg[i] for i in idx])
print(f"    fine grid spot check (61 points): independent value minus lower bound in [{gg.min():.3e}, {gg.max():.3e}]")
print(f"(2) gate P(T<=39) at s=11.74: {stats.ncx2.cdf(39,d,11.74**2/2):.12e}")
# (3) conditional coverage of the positive-part Stein sphere at mean norm rho
gz,wz=np.polynomial.legendre.leggauss(400)
def H(rho,q):
    z=gz*9.5; w=wz*9.5*stats.norm.pdf(z); out=0.0; mono=True
    for zi,wi in zip(z,w):
        v=rho+zi
        def lhs(S):
            n2=v*v+S; sh=max(1-a/n2,0.0)
            return (sh*v-rho)**2+sh*sh*S-q
        Sg=np.linspace(0,400,2001); L=np.array([lhs(S) for S in Sg])
        if L[0]>0 and (np.diff(L)>-1e-12).all(): continue
        # covered set in S: union of intervals where L<=0
        sgn=L<=0; p=0.0
        edges=np.flatnonzero(np.diff(sgn.astype(int))!=0)
        pts=[0.0] if sgn[0] else []
        for e in edges: pts.append(optimize.brentq(lhs,Sg[e],Sg[e+1]))
        if sgn[-1]: pts.append(Sg[-1])
        if len(pts)>2: mono=False
        for lo,hi in zip(pts[0::2],pts[1::2]): p+=stats.chi2.cdf(hi,d-1)-stats.chi2.cdf(lo,d-1)
        out+=wi*p
    return out,mono
for q,name in ((q95,'exact .95'),(qlit,'literal 37.652484')):
    F=stats.chi2.cdf(q,d)
    h0,_=H(44/np.sqrt(2),q)
    print(f"(3) {name}: F={F:.12f}; H(44/sqrt2)={h0:.10f} (certified lower bound .9567660062)")
F=stats.chi2.cdf(q95,d); k=d/2; x=q95/2
K=a*(d-2-a/2)*np.exp(-x+k*np.log(x)-special.gammaln(k+1))
print(f"(4) closed-form K={K:.6f}; numerically (H-F)rho^2:", ", ".join(f"rho={r}: {(H(r,q95)[0]-F)*r*r:.4f}" for r in (30,60,120,300,1000)))
rh=np.r_[np.linspace(np.sqrt(q95)+.01,12,25),np.linspace(12.5,60,40)]
Hv=np.array([H(r,q95)[0] for r in rh])
print(f"    H on rho in ({rh[0]:.3f}, 60): max {Hv.max():.6f} at {rh[Hv.argmax()]:.3f}; decreasing on the grid: {bool((np.diff(Hv)<1e-10).all())}; min-F={Hv.min()-F:.3e}")
rl=np.linspace(0,np.sqrt(q95),14); Hl=np.array([H(r,q95)[0] for r in rl]); print(f"    H on [0,c]: min {Hl.min():.6f} (>= F required), at rho={rl[Hl.argmin()]:.3f}")
# (5) second derivative of coverage in s by finite differences
for s in (0.0,3.0,6.36,9.0,11.0):
    e=.05; f=[Q.coverage(max(s+t,0),1/3,39.0,24.5,a,qlit) for t in (-e,0,e)] if s>0 else None
    if f: print(f"(5) s={s}: f''~{(f[0]-2*f[1]+f[2])/e**2:+.4f} (bound used 1; 2phi(1)={2*stats.norm.pdf(1):.4f})")

"""Independent numerical check of the zero-bias bounds in lower_bound.md (d = 25, delta = .05, n = 1).
V1: the two strict inequalities behind the lower bound 23.427 < nR(0)^2 (section 3 there);
V2: the gated pooled ball with the 99.9% trusted fallback (section 6), pooled-branch miss and zero-bias joint success;
V3: the constants of the fixed-delta second-order expansion (section 4) and the midpoint-rule comparison.
"claimed" in the printed lines refers to the values stated in lower_bound.md.
Not a certificate: ordinary double precision, Gauss-Legendre quadrature and a Monte Carlo cross-check.
Run: python check_bracket.py > check_bracket.log"""
import numpy as np
from scipy import stats, optimize, special
d=25; delta=.05
# ---- (V1) lower certificate: q=23.427, k=1.23, c=38.11
q,k,c=23.427,1.23,38.11
print("V1 lower: F(c)F(2q) =",stats.chi2.cdf(c,d)*stats.chi2.cdf(2*q,d),"(claimed < 0.949998721691294)")
print("V1 lower: F(c/(1+k/2))[1-F(q(2+k)/(1+k))] =",stats.chi2.cdf(c/(1+k/2),d)*stats.chi2.sf(q*(2+k)/(1+k),d),"(claimed > 0.0500092238230686)")
# ---- (V2) upper rule: centre (2X+Y)/3, pool iff T=|Y-X|^2/2 <= 39, squared radius 24.5; else exact 99.9% trusted ball
thr,cap=39.0,24.5
gu,wu=np.polynomial.legendre.leggauss(200)          # u in [-1,1]
gt,wt=np.polynomial.legendre.leggauss(400)          # t in [0,thr]
t=(gt+1)/2*thr; wt_=wt*thr/2
def miss(s):
    """P_s(T<=39 and theta not in small ball); D~N(b,2I), T~ncx2(d,s^2/2); given T=t the cosine u of (D,b) has density
    prop. to exp(s*sqrt(2t)*u/2... ) (1-u^2)^((d-3)/2); the centre error given D is N(b/2-D/6, I/2)."""
    lam=s*s/2
    ft=stats.ncx2.pdf(t,d,lam) if lam>0 else stats.chi2.pdf(t,d)
    kap=s*np.sqrt(t/2)*1.0                               # exponent coefficient: (b.D)/2 = s*sqrt(2t)*u/2 = s*sqrt(t/2)*u
    logw=kap[:,None]*gu[None,:]+(d-3)/2*np.log1p(-gu[None,:]**2)
    logw-=logw.max(1,keepdims=True); w=np.exp(logw)*wu[None,:]; w/=w.sum(1,keepdims=True)
    ell=s*s/2+t[:,None]/9-(2/3)*s*np.sqrt(t[:,None]/2)*gu[None,:]
    sf=stats.ncx2.sf(2*cap,d,np.maximum(ell,1e-300))
    return float((wt_*ft*(w*sf).sum(1)).sum())
def success0():
    ell=t/9
    return float((wt_*stats.chi2.pdf(t,d)*stats.ncx2.cdf(2*cap,d,np.maximum(ell,1e-300))).sum())
S=np.arange(0,14.0001,.05); m=np.array([miss(s) for s in S])
i=m.argmax()
print(f"V2 upper: max over s in [0,14] step .05 of pooled-branch miss = {m.max():.6f} at s={S[i]:.2f}  (claimed <= 0.04776 on the grid, <= 0.048364 everywhere)")
print(f"V2 upper: miss at s=12: {miss(12.0):.3e}  (claimed bound 0.0125 for s>=12)")
print(f"V2 upper: total miss bound with .001 fallback = {m.max()+.001:.6f}")
print(f"V2 upper: zero-bias P(T<=39 and covered) = {success0():.7f}  (claimed > 0.9533398)")
# Monte Carlo cross-check at the worst s and at s=0
rng=np.random.default_rng(20261208)
def mc(s,N=1_000_000):
    b=np.zeros(d); b[0]=s; acc=0; mis=0
    for _ in range(4):
        e0=rng.standard_normal((N//4,d)); e1=rng.standard_normal((N//4,d))
        T=((b+e1-e0)**2).sum(1)/2; err=(2*e0+e1+b)/3
        a=T<=thr; acc+=a.sum(); mis+=(a&((err**2).sum(1)>cap)).sum()
    return acc/N,mis/N
a,mm=mc(S[i]); print(f"V2 MC at s={S[i]:.2f}: accept {a:.4f}, accept-and-miss {mm:.5f} (quadrature {m[i]:.5f})")
a,mm=mc(0.0); print(f"V2 MC at s=0: accept-and-cover {a-mm:.5f} (quadrature {success0():.5f})")
# ---- (V3) fixed-delta second-order constant at zero bias
zs=stats.norm.ppf(np.sqrt(delta))
y=optimize.brentq(lambda y:stats.norm.cdf(y+2*zs)*stats.norm.cdf(y)-(1-delta),0,10); x=y+2*zs
print(f"V3: x={x:.10f} y={y:.10f} c=y/sqrt2={y/np.sqrt(2):.10f} (claimed 1.6518716401, 3.1720087904, 2.2429489257)")
print(f"V3: alpha={stats.norm.sf(x):.8f} beta={stats.norm.sf(y):.9f} (claimed 0.04928036, 0.000756942); Phi((x-y)/2)^2={stats.norm.cdf((x-y)/2)**2:.6f}")
print(f"V3: d/2+sqrt(d/2)*y at d=25 = {d/2+np.sqrt(d/2)*y:.3f}  (certified bracket 23.427..24.5)")
for dl in (1e-4,1e-8,1e-16,1e-40):
    zs_=stats.norm.ppf(np.sqrt(dl)); yy=optimize.brentq(lambda y:stats.norm.cdf(y+2*zs_)*stats.norm.cdf(y)-(1-dl),0,60)
    print(f"V3: delta={dl:g}: c/sqrt(L)={yy/np.sqrt(2)/np.sqrt(np.log(1/dl)):.4f}  (limit 1+sqrt2={1+np.sqrt(2):.4f})")
# exact finite-d version of the asymptotically optimal pooled-at-M rule, for comparison at d=25
def pooled_M(q_):
    cA=stats.chi2.ppf((1-delta)/stats.chi2.cdf(2*q_,d),d)
    lam=np.linspace(0,300,60001)
    return (stats.ncx2.cdf(cA,d,np.maximum(lam,1e-12))*stats.ncx2.sf(2*q_,d,np.maximum(lam,1e-12))).max()
print("V3: pooled-at-M, whole-space fallback: smallest feasible q at d=25 ~",optimize.brentq(lambda q_:pooled_M(q_)-delta,24,31))

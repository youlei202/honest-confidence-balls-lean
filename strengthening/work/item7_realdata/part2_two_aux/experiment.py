"""Shared rule definitions and prepared-input checks for part 2. CPU, n=1."""
import csv, ctypes, hashlib, io, math, os, sys
from functools import lru_cache
from pathlib import Path
import numpy as np
from scipy.stats import chi2, beta
HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent.parent/'item2_sim'
sys.path[:0]=[str(SOURCE),str(SOURCE/'code')]
import two_aux_rules as ref
from auxiliary_confidence_balls import two_auxiliary_contact_ball, _chi_upper

SHA='432cdeefa85bf145e0452e72f286c19c9c9f07b641de2b64646352d9098761d6'
LEVEL=int(os.environ.get('PART2_LEVEL','95'))
assert LEVEL in (95,99)
ALPHA=(100-LEVEL)/100
OUT=HERE if LEVEL==95 else HERE/'level99'
# Prespecified slack for fitted-to-the-boundary comparators, never for the four main rules.
CONTROL_ALPHA=.0475 if LEVEL==95 else .009
HYB='hybrid_no_honesty_proof'
SCREEN,HULL,CONTACT='screened_union','exact_pivot_hull','manuscript'
TR,RA,RB='trusted','revealed_A','revealed_B'
RULES=(SCREEN,HULL,HYB,CONTACT,TR,RA,RB)
DIAGNOSTICS=tuple(r+'_no_slack' for r in (TR,RA,RB))
SCENARIOS=('bench_scen_-0.10','bench_scen_-0.05','bench','bench_scen_+0.05','bench_scen_+0.10')
SCEN_IDS=('minus10','minus05','base','plus05','plus10')
DIMS=(8,4)
LENGTHS=(0.,.25,.5,.75,1.,1.5,2.,3.,4.,5.,6.,8.,10.,12.,16.,20.,24.)
DIRECTIONS=('first','equal','observed')
LABELS=('A_biased','B_biased','both_biased')
N=250000
SEED=2026121002
REAL_SEED=2026121003
def write(path,rows):
    rows=list(rows)
    assert rows
    with open(OUT/path,'w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
def read(path):
    with open(OUT/path,newline='') as f:
        return list(csv.DictReader(f))
def rows():
    raw=(HERE.parent/'prepared/vaccine_waves.csv').read_bytes()
    if hashlib.sha256(raw).hexdigest()!=SHA:
        raise ValueError('Input hash mismatch')
    return list(csv.DictReader(io.StringIO(raw.decode('utf-8'))))
def chosen():
    full=rows()
    dates=sorted({r['auxB_end'] for r in full})
    sub=sorted([min([r for r in full if r['auxB_end']==b],
                    key=lambda r:(abs(int(r['auxB_gap_days'])),r['wave_end'])) for b in dates],
               key=lambda r:r['wave_end'])
    assert len(full)==11 and len(sub)==len({r['auxA_end'] for r in sub})==8
    assert sum(r['wave_end']<='2021-03-08' for r in sub)==4
    return sub
def norm2(a):
    return np.einsum('ij,ij->i',a,a)
def unit(x):
    return x/np.linalg.norm(x)
class Config:
    def __init__(self,d):
        assert d in DIMS
        self.d=d
        self.rows=chosen()[:d]
        self.dates=[r['wave_end'] for r in self.rows]
        col=lambda key: np.array([float(r[key]) for r in self.rows])
        self.se=col('trusted_se')
        self.ratios=np.stack([col('aux'+j+'_se')/self.se for j in 'AB'],axis=1)
        self.mx=self.ratios.max(axis=0)
        self.extra=np.sqrt(self.mx**2-self.ratios**2)
        self.gamma=np.diag([1.,*self.mx**2])
        self.raw=np.stack([col(k)/self.se for k in ('trusted_est','auxA_aligned','auxB_aligned')],axis=1)
        self.bench=np.stack([col(k)/self.se for k in SCENARIOS])
        self.dirs={k:np.stack([unit(v) for v in vals],axis=1) for k,vals in (
            ('first',[np.eye(d)[0]]*2),('equal',[np.ones(d)]*2),
            ('observed',list((self.raw[:,1:]-self.raw[:,[0]]).T)))}
        assert np.isfinite(self.raw).all() and np.all(self.ratios>0)
        assert np.allclose(self.extra**2+self.ratios**2,self.mx**2,atol=1e-15,rtol=1e-15)
        self.s=self.mx**2/(1+self.mx**2)
        self.b=np.array([self.s[1]-1,1-self.s[0]])
        self.tr2=chi2.isf(CONTROL_ALPHA,d)
        self.contact2=_chi_upper(d,math.log(1/ALPHA)+math.log(12))
    def noise(self,rng,n):
        # Original observations first, then separate independent augmentation.
        z=rng.standard_normal((n,self.d,3))
        z[:,:,1:]*=self.ratios
        z[:,:,1:]+=rng.standard_normal((n,self.d,2))*self.extra
        return z
    def real(self):
        z=self.raw.copy()
        z[:,1:]+=np.random.default_rng(REAL_SEED).standard_normal((self.d,2))*self.extra
        return z[None,:,:]
    def bias(self,label,direction,length):
        present=np.array([label!='B_biased',label!='A_biased'])
        return self.dirs[direction]*present*length
@lru_cache(None)
def _native():
    lib=ctypes.CDLL(str(HERE/'hull.so'))
    ptr=np.ctypeslib.ndpointer(dtype=np.float64,ndim=1,flags='C_CONTIGUOUS')
    lib.hull.argtypes=[ctypes.c_int,ptr]+[ctypes.c_double]*5+[ptr,ptr]
    lib.hull.restype=None
    return lib.hull
def hull(c,t,alpha):
    q,h=ref.cutoffs(c.d,alpha,'hull')
    x=np.empty_like(t)
    r2=np.empty_like(t)
    assert np.all(c.b!=0)
    _native()(len(t),t,*c.b,*(q*c.s),h,x,r2)
    return x,r2
def evaluate(c,z,controls=True):
    """Return squared radii, centres and decision metadata in trusted-SE units."""
    assert z.shape[1:]==(c.d,3)
    T=z[:,:,0]
    da=z[:,:,1]-T
    db=z[:,:,2]-T
    m1=T+(1-c.s[0])*da
    m2=T+(1-c.s[1])*db
    diff=m2-m1
    t=np.sqrt(norm2(diff))
    crit,pairq,tfq=ref.cutoffs(c.d,.1*ALPHA,'screen')
    keep=[]
    for j,(dj,dk) in enumerate(((da,db),(db,da))):
        v=1+c.mx[j]**2
        w=dk-dj/v
        keep.append(-np.einsum('ij,ij->i',dj,w)<=crit*np.sqrt(v)*np.sqrt(norm2(w)))
    ka,kb=keep
    r1,r2=np.sqrt(c.s*pairq)
    R=np.maximum(max(r1,r2),(t+r1+r2)/2)
    xs=np.divide(R-r1,t,out=np.zeros_like(t),where=t>0)
    xs=np.where(R<=max(r1,r2),float(r2>r1),xs)
    xs=np.where(ka&kb,xs,kb.astype(float))
    cs=np.where((ka|kb)[:,None],m1+xs[:,None]*diff,T)
    rs=np.select([ka&kb,ka,kb],[R**2,r1*r1,r2*r2],default=tfq)
    x,rh=hull(c,t,ALPHA)
    xh,rhalf=hull(c,t,.5*ALPHA)
    take=rhalf<=rs
    full=lambda y: np.full(len(T),y)
    balls={SCREEN:(rs,cs),HULL:(rh,m1+x[:,None]*diff),
           HYB:(np.where(take,rhalf,rs),np.where(take[:,None],m1+xh[:,None]*diff,cs)),
           CONTACT:(full(c.contact2),T),TR:(full(c.tr2),T),
           RA:(full(c.tr2*c.s[0]),m1), RB:(full(c.tr2*c.s[1]),m2)}
    if controls:
        q0=chi2.isf(ALPHA,c.d)
        for name,center,s in zip(DIAGNOSTICS,[T,m1,m2],[1.,*c.s]):
            balls[name]=(full(q0*s),center)
    return balls,dict(keep_A=ka,keep_B=kb,take_hull=take,screen_x=xs,hull_x=x,half_x=xh)
@lru_cache(100000)
def cp(k,n):
    return (float(beta.ppf(.025,k,n-k+1)) if k else 0.,
            float(beta.isf(.025,k+1,n-k)) if k<n else 1.,
            float(beta.ppf(.05,k,n-k+1)) if k else 0.)
def rate(k,n):
    lo,hi,one=cp(int(k),n)
    return dict(hits=int(k),draws=n,estimate=k/n,lower95=lo,upper95=hi,lower95_one_sided=one)
def eligible(d):
    return [r['rule'] for r in read('gate.csv') if int(r['d'])==d and r['decision']=='pass' and r['rule'] in RULES]

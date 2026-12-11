"""Common data, model and floating-point quadrature. Run from this directory."""
from pathlib import Path
import csv, hashlib, math, os, sys, ctypes as ct, functools
import numpy as np
from scipy import optimize, special, stats
from scipy.special._ufuncs import _ncx2_cdf
from numpy.ctypeslib import ndpointer
from numpy.polynomial.legendre import leggauss
ROOT=Path(__file__).resolve().parent
INPUT=ROOT.parent/'prepared/vaccine_waves.csv'
HASH='432cdeefa85bf145e0452e72f286c19c9c9f07b641de2b64646352d9098761d6'
sys.path.insert(0,str(ROOT.parents[1]/'item1_rule'))
from rule_family import hc_cutoff
LEVEL=.95
TARGET=.9525
ETA=.0001
SEED=202612102375
def source():
    assert hashlib.sha256(INPUT.read_bytes()).hexdigest()==HASH
    with open(INPUT) as f: rows=list(csv.DictReader(f))
    assert len(rows)==len(set(r['wave_end'] for r in rows))==11
    return rows
def selected(tag):
    key='aux'+tag
    data={}
    for row in sorted(source(),key=lambda r:(abs(int(r[key+'_gap_days'])),r['wave_end'])):
        data.setdefault(row[key+'_end'],row)
    rows=sorted(data.values(),key=lambda r:r['wave_end'])
    assert len(rows)=={'A':11,'B':8}[tag]
    return rows
def save(name,records):
    with open(ROOT/name,'w',newline='') as f:
        cw=csv.DictWriter(f,fieldnames=records[0]);cw.writeheader();cw.writerows(records)
def read(name):
    with open(ROOT/name) as f: return list(csv.DictReader(f))
def parameters(tag):
    ratios=np.array([float(x['aux'+tag+'_se'])/float(x['trusted_se']) for x in selected(tag)])
    assert np.all(np.isfinite(ratios)) and np.all(ratios>0)
    return ratios
@functools.lru_cache(None)
def nodes(n):
    x,w=leggauss(n)
    return np.ascontiguousarray(x),np.ascontiguousarray(w)
class Model:
    def __init__(self,tag):
        self.tag=tag
        self.ratios=parameters(tag); self.d=d=len(self.ratios); self.q=q=max(self.ratios)
        self.L=np.sqrt(1+q*q); self.l=self.L**-2; self.sig=q/self.L
        self.tr=np.sqrt(stats.chi2.ppf(LEVEL,d))
        self.c=np.sqrt(stats.chi2.ppf(TARGET+ETA,d))
        self.a0=hc_cutoff(d,self.c**2)
        self.a=np.floor(.9995*self.a0*1000)/1000
    def gateprob(self,s,G):
        return _ncx2_cdf((G/self.L)**2,self.d,(np.asarray(s)/self.L)**2)
    def gateq(self,s,p=TARGET):
        return self.L*np.sqrt(stats.ncx2.ppf(p,self.d,(s/self.L)**2))
    def pooled(self,s,w,r):
        v=(1-w)**2+(w*self.q)**2
        return _ncx2_cdf(r*r/v,self.d,(s*w)**2/v)
class Quad(Model):
    def __init__(self,tag,order=(12,8,12),rs=24,ts=32):
        super().__init__(tag)
        self.order=order
        self.rs,self.ts,self.r0=rs,ts,1.
        rgrid=np.arange(self.r0,6.1,1/rs)[:,None]
        tgrid=np.arange(-10*ts,10*ts+1)/ts
        self.tab=np.ascontiguousarray(_ncx2_cdf((rgrid/self.sig)**2,self.d,
                                    np.maximum(0,rgrid/self.sig+tgrid)**2))
        lib=ct.CDLL(str(ROOT/'quadrature.so'))
        self._p=lib.parts; self._p.restype=None
        I,D,U=ct.c_int,ct.c_double,ndpointer(dtype='float64',flags='C_CONTIGUOUS')
        self._p.argtypes=[I,D,D,D,D,D,D,I,U,U,I,I,U,U,I,I,U,U,U,I,I,D]
    def parts(self,s,w,G,r,which=3,order=None):
        assert 1.15<r<5.9 and G>0
        ss=np.ascontiguousarray(s,dtype='float64').reshape(-1)
        out=np.empty((ss.size,2),dtype='float64')
        n,npanels,m=order or self.order
        self._p(self.d,self.q,self.a,self.c,w,G,r,ss.size,ss,out,which,n,*nodes(n),npanels,m,*nodes(m),self.tab,self.rs,self.ts,self.r0)
        return out[0] if np.ndim(s)==0 else out
    def joint(self,s,w,G,r,**kw):return float(self.parts(s,w,G,r,which=1,**kw)[0])
    def H(self,s,w,G,r,**kw):return self.parts(s,w,G,r,**kw).sum(axis=-1)


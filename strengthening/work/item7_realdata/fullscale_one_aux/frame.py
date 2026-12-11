"""Input verification and exact with-replacement frame geometry. Run with Python -I -B."""
import csv, hashlib, io, os, sys
from collections import Counter
from pathlib import Path
import numpy as np
from scipy import linalg, special, stats, optimize
from types import SimpleNamespace
ROOT=Path(__file__).resolve().parent
SOURCE=ROOT.parent/'sources'
ACS=SOURCE/'acs_ppi/census_healthcare.npz'
AIR=SOURCE/'purpleair/withheldfinaldataset_Fig7.csv'
HASH={ACS:'86b01e52488e0415c04ad0c817ebceacb20903eb3dbf419548b89559d544e535',
      AIR:'b58140ecf0b6d4cae0e853d078b786af4f10375961bda17c2b36c93b62b4d7a7'}
NS=[500,1000,2000,5000]
DESIGNS=[('census',20),('census',1),('corrected',20),('corrected',1),('raw',20)]
D=10
Q=float(stats.chi2.ppf(.95,D))
def read(name):
    with open(ROOT/name,newline='') as h:return list(csv.DictReader(h))
def write(name,rows):
    assert len(rows)>0
    with open(ROOT/name,'w',newline='') as h:
        w=csv.DictWriter(h,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
def verified(path):
    assert sys.flags.isolated and sys.dont_write_bytecode
    data=path.read_bytes()
    assert hashlib.sha256(data).hexdigest()==HASH[path]
    return data
def sources():
    with np.load(io.BytesIO(verified(ACS)),allow_pickle=False) as z:
        y=z['Y'].astype(float)
        h=z['Yhat'].astype(float)
        inc=z['X'][:,0].astype(float)
    assert y.shape==h.shape==inc.shape==(318215,) and np.isfinite(inc).all()
    assert np.isin(y,[0,1]).all() and ((h>=0)&(h<=1)).all()
    edges=np.array([10,20,30,40,50,65,80,100,150])*1000
    g=np.searchsorted(edges,inc,side='right')
    names=['<10k','10–20k','20–30k','30–40k','40–50k','50–65k','65–80k','80–100k','100–150k','≥150k']
    out={'census':(names,g,y,h)}
    reader=list(csv.DictReader(io.StringIO(verified(AIR).decode('utf8'))))
    keys={}
    count=0
    for r in reader:
        fields=[r[k].strip() for k in ('State','ID','Date','PM25FM','PM25cf1','PM25PAcor_withholding')]
        if any(v.lower() in {'','na','nan','null'} for v in fields):continue
        vals=np.array(fields[3:],dtype=float)
        if not np.isfinite(vals).all():continue
        keys.setdefault(tuple(fields[:3]),[]).append(vals)
        count+=1
    assert len(keys)==9692
    states=sorted(s for s,c in Counter(k[0] for k in keys).items() if c>=120)
    assert states=='AK AZ CA IA KS NC OK VT WA WI'.split()
    keep=[(key[0],np.mean(vals,axis=0)) for key,vals in keys.items() if key[0] in states]
    assert len(keep)==9368
    gs=np.array([states.index(s) for s,v in keep])
    fm,raw,cor=np.array([v for s,v in keep]).T
    out['corrected']=(states,gs,fm,cor)
    out['raw']=(states,gs,fm,raw)
    print('Hash verified',HASH,flush=True)
    print('Census',len(y),'sensor original',len(reader),'complete',count,'keys',len(keys),'retained',len(keep),flush=True)
    return out
def geometry(data):
    names,g,y,h=data
    N=len(g)
    p=np.bincount(g,minlength=D)/N
    def moments(z):
        v=np.ascontiguousarray(z/p[g])
        mu=np.bincount(g,weights=v,minlength=D)/N
        C=np.diag(np.bincount(g,weights=v*v,minlength=D)/N)-np.outer(mu,mu)
        return v,mu,C
    U,theta,T=moments(y)
    A,eta,F=moments(h)
    lam,W=linalg.eigh(F,T)
    b=W.T@(eta-theta)
    assert np.all(lam>0)
    np.testing.assert_allclose(W.T@T@W,np.eye(D),atol=2e-13)
    np.testing.assert_allclose(W.T@F@W,np.diag(lam),atol=2e-13)
    return SimpleNamespace(names=names,g=g.astype(np.int32),N=N,p=p,U=U,A=A,theta=theta,eta=eta,T=T,F=F,lam=lam,W=W,b=b)
def calibration(source,mult):
    r,=[z for z in read('calibration.csv') if z['source']==source and int(z['mult'])==mult]
    return SimpleNamespace(**{k:float(v) for k,v in r.items() if k!='source'})
def record():
    inp=sources()
    bands=[];coords=[];mat=[];geom=[]
    for src,data in inp.items():
        u=geometry(data)
        corr=u.T/np.sqrt(np.outer(np.diag(u.T),np.diag(u.T)))
        for i in range(D):
            bands.append(dict(source=src,group=u.names[i],count=int(round(u.p[i]*u.N)),share=u.p[i],truth=u.theta[i],proxy=u.eta[i],bias=u.eta[i]-u.theta[i]))
            coords.append(dict(source=src,index=i+1,variance_ratio_equal_n=u.lam[i],r20=np.sqrt(u.lam[i]/20),r1=np.sqrt(u.lam[i]),bias_per_sqrt_n=u.b[i]))
            for j in range(D):
                mat.append(dict(source=src,row=i+1,col=j+1,C_trusted=u.T[i,j],C_aux=u.F[i,j],W=u.W[i,j]))
        for s,t in DESIGNS:
            if s!=src:continue
            r=np.sqrt(u.lam/t)
            for n in NS:
                bw=np.sqrt(n)*np.linalg.norm(u.b)
                geom.append(dict(source=src,mult=t,n=n,m=t*n,frame_N=u.N,B_W=bw,B_W_sample_cov=bw*np.sqrt((u.N-1)/u.N),
                    min_ratio=r.min(),max_ratio=r.max(),min_trusted_corr=corr.min(),min_expected_count=n*u.p.min()))
                print(geom[-1])
    write('frame_groups.csv',bands)
    write('coordinates.csv',coords)
    write('matrices.csv',mat)
    write('geometry.csv',geom)
if __name__=='__main__':record()

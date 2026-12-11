"""Two locked finite frames. Input only as numeric data with python -I -B."""
import csv,hashlib,io,os,sys,struct
from pathlib import Path
from types import SimpleNamespace
import numpy as np
from scipy import linalg, special, stats, optimize
ROOT=Path(__file__).resolve().parent
SOURCE=ROOT.parent/'sources'
NH=SOURCE/'nhanes_chol'
TC=NH/'P_TCHOL.xpt'
BIO=NH/'P_BIOPRO.xpt'
DEMO=NH/'P_DEMO.xpt'
GAL=SOURCE/'galaxy_ppi/galaxies.npz'
HASH={TC:'759cd9c408b5d1b91f6cfb5d5e67920a301f7478c0e90ce7adf4bbd277a45ac8',
 BIO:'f242cb9f9da5787f77d81ffb02822350e01cea4adf072d23bc96eb008182010c',
 DEMO:'2e46c6c26bf77cd8989f64011ace12cbf42c0f3e03414eb59acc5328c8f87913',
 GAL:'7be1d40a049f524fc51e150281541359a47c5eca80343dfac5b1c457fd7eae99'}
NS=[500,1000,2000,5000]
SOURCES=['cholesterol','galaxy']
DESIGNS=[(s,t) for s in SOURCES for t in (20,1)]
DIMS=dict(cholesterol=12,galaxy=20)
def cap(d):return float(stats.chi2.ppf(.95,d))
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
def read_xpt(path, want):
    raw = verified(path); i = raw.index(b'HEADER RECORD*******NAMESTR HEADER RECORD!!!!!!!'); nvar = int(raw[i+54:i+58]); p = i + 80; cols = []
    for v in range(nvar):
        ntype, _, nlng, _, name = struct.unpack('>hhhh8s', raw[p:p+16]); npos = struct.unpack('>l', raw[p+84:p+88])[0]
        cols.append((name.decode().strip(), ntype, nlng, npos)); p += 140
    j = raw.index(b'HEADER RECORD*******OBS     HEADER RECORD!!!!!!!', p) + 80; rowlen = sum(c[2] for c in cols)
    body = np.frombuffer(raw[j:j + (len(raw) - j)//rowlen*rowlen], dtype=np.uint8).reshape(-1, rowlen); body = body[~(body == 0x20).all(1)]
    out = {}
    for name, ntype, nlng, npos in cols:
        if name in want:
            assert ntype == 1 and nlng == 8
            u = np.ascontiguousarray(body[:, npos:npos+8]).view('>u8')[:, 0]; frac = (u & np.uint64(0x00ffffffffffffff)).astype(float)
            ex = ((u >> np.uint64(56)) & np.uint64(0x7f)).astype(float); val = np.where(u >> np.uint64(63), -1.0, 1.0)*frac/2.0**56*16.0**(ex - 64)
            out[name] = np.where((frac == 0) & (body[:, npos] != 0), np.nan, val)
    return out
def sources():
    t=read_xpt(TC,{'SEQN','LBXTC'})
    b=read_xpt(BIO,{'SEQN','LBXSCH'})
    d=read_xpt(DEMO,{'SEQN','RIAGENDR','RIDAGEYR'})
    for z in (t,b,d):
        ids=z['SEQN']
        assert np.isfinite(ids).all() and (ids==ids.astype(int)).all() and len(np.unique(ids))==len(ids)
    dem={int(i):(sex,age) for i,sex,age in zip(d['SEQN'],d['RIAGENDR'],d['RIDAGEYR'])}
    bi={int(i):v for i,v in zip(b['SEQN'],b['LBXSCH'])}
    records=[]
    for seq,z in zip(t['SEQN'],t['LBXTC']):
        i=int(seq)
        if i not in dem or i not in bi:continue
        sex,age=dem[i]
        if age>=20 and np.isfinite(z) and np.isfinite(bi[i]):
            assert sex in (1,2)
            records.append((int(sex),int(age),z,bi[i]))
    sex,age,y,h=np.array(records).T
    g=(sex.astype(int)-1)*6+np.minimum(age.astype(int)//10-2,5)
    assert len(g)==7878 and np.bincount(g).tolist()==[548,540,604,633,775,707,612,678,649,732,738,662]
    names=[f'sex {i} / {j}' for i in (1,2) for j in ('20–29','30–39','40–49','50–59','60–69','70+')]
    out={'cholesterol':(names,g,y,h)}
    print('SHA256 verified for three transport files. Rows before join',len(t['SEQN']),len(b['SEQN']),len(d['SEQN']),'retained',len(g),
          'correlation',np.corrcoef(y,h)[0,1],'identical fraction',(y==h).mean(),flush=True)
    with np.load(io.BytesIO(verified(GAL)),allow_pickle=False) as z:
        y=z['Y'].astype(float)
        h=z['Yhat'].astype(float)
    assert y.shape==h.shape==(16743,) and np.isin(y,[0,1]).all() and np.all((h>=0)&(h<=1))
    idx=(h>=.1)&(h<=.9)
    y,h=y[idx],h[idx]
    g=np.empty(len(y),dtype=int)
    o=np.argsort(h,kind='stable')
    for j,ix in enumerate(np.array_split(o,20)):g[ix]=j
    assert len(y)==5936 and np.bincount(g).tolist()==[297]*16+[296]*4
    out['galaxy']=([f'score group {j+1:02}' for j in range(20)],g,y,h)
    print('Galaxy SHA256 verified. Rows',len(idx),'retained',len(y),'boundary ties',sum(h[o[i]]==h[o[i-1]] for i in np.cumsum(np.bincount(g))[:-1]),flush=True)
    return out
def geometry(data):
    names,g,y,h=data
    D=len(names)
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
    return SimpleNamespace(d=D,names=names,g=g.astype(np.int32),N=N,p=p,U=U,A=A,theta=theta,eta=eta,T=T,F=F,lam=lam,W=W,b=b)
def calibration(source,mult):
    r,=[z for z in read('calibration.csv') if z['source']==source and int(z['mult'])==mult]
    return SimpleNamespace(**{k:float(v) for k,v in r.items() if k!='source'})
def record():
    inp=sources()
    bands=[];coords=[];mat=[];geom=[]
    for src,data in inp.items():
        u=geometry(data)
        D=len(u.names)
        corr=u.T/np.sqrt(np.outer(np.diag(u.T),np.diag(u.T)))
        for i in range(D):
            bands.append(dict(source=src,group=u.names[i],count=int(round(u.p[i]*u.N)),share=u.p[i],truth=u.theta[i],proxy=u.eta[i],bias=u.eta[i]-u.theta[i],proxy_min=data[3][data[1]==i].min(),proxy_max=data[3][data[1]==i].max()))
            coords.append(dict(source=src,index=i+1,variance_ratio_equal_n=u.lam[i],r20=np.sqrt(u.lam[i]/20),r1=np.sqrt(u.lam[i]),bias_per_sqrt_n=u.b[i]))
            for j in range(D):
                mat.append(dict(source=src,row=i+1,col=j+1,C_trusted=u.T[i,j],C_aux=u.F[i,j],W=u.W[i,j]))
        for s,t in DESIGNS:
            if s!=src:continue
            r=np.sqrt(u.lam/t)
            for n in NS:
                bw=np.sqrt(n)*np.linalg.norm(u.b)
                geom.append(dict(source=src,mult=t,n=n,m=t*n,frame_N=u.N,B_W=bw,d=D,
                    min_ratio=r.min(),max_ratio=r.max(),min_trusted_corr=corr.min(),min_expected_count=n*u.p.min()))
                print(geom[-1])
    write('frame_groups.csv',bands)
    write('coordinates.csv',coords)
    write('matrices.csv',mat)
    write('geometry.csv',geom)
if __name__=='__main__':record()

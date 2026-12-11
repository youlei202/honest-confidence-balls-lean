"""Paired method comparisons in the true or re-estimated generalized eigenbasis."""
import sys,time,math,multiprocessing
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import *
from pool import quantiles
from draw import locked,R,BLOCK,TEMP,CUTS,digest_arrays
from concurrent.futures import ProcessPoolExecutor
from scipy.special import betainc
GAUSS=1000000
GS=238402
BATCH=5000
METHODS=['trusted','gated','pool']
MODES=['known','estimated']
def sq(x):return np.einsum('ij,ij->i',x,x)
def evaluate(x,y,v,par,pooled_sq):
    Q=par.q
    z=y-x
    dist=sq(z)
    inside=dist<=par.G
    weight=np.where(inside,par.w,par.a/np.maximum(par.a,dist))
    gateerr=sq(x+weight[:,None]*z)
    gateq=np.where(inside,par.k,Q)
    poolerr=sq(x+z/(1+v))
    count=len(x)
    result=np.empty((count,6))
    result[:,0]=sq(x)<=Q
    result[:,1]=gateerr<=gateq
    result[:,2]=poolerr<=pooled_sq
    result[:,3]=inside
    result[:,4]=np.sqrt(pooled_sq/Q)
    result[:,5]=dist
    assert np.all(result[:,4]<1)
    return result
def transformed(x,y,L,F,par,diag_check):
    # L L' is the trusted covariance in the input coordinates, F the auxiliary covariance.
    inv=np.linalg.inv(L)
    B=inv@F@inv.transpose(0,2,1)
    v,V=np.linalg.eigh(B)
    if v.min() < -1.e-8: raise ArithmeticError(v.min())
    v=np.maximum(v,0.)
    W=inv.transpose(0,2,1)@V
    xx=np.einsum('ij,ijk->ik',x,W)
    yy=np.einsum('ij,ijk->ik',y,W)
    vs=v/(1+v)
    qpool=quantiles(vs)
    if diag_check:
        idx=np.unique(np.r_[np.arange(min(300,len(xx))),vs.min(1).argmin(),vs.max(1).argmax()])
        fine=quantiles(vs[idx],True)
        np.testing.assert_allclose(qpool[idx],fine,rtol=1.e-8,atol=1.e-12)
        # Direct trusted Mahalanobis norm and GLS expression in the input basis.
        T=L[idx]@L[idx].transpose(0,2,1)
        Cp=x[idx]+(T@np.linalg.solve(T+F[idx],(y[idx]-x[idx])[:,:,None]))[:,:,0]
        check=np.linalg.solve(L[idx],Cp[:,:,None])[:,:,0]
        np.testing.assert_allclose(sq(check),sq(xx[idx]+(yy[idx]-xx[idx])/(1+v[idx])),rtol=1e-9,atol=1e-10)
        np.testing.assert_allclose(sq(np.linalg.solve(L[idx],x[idx,:,None])[:,:,0]),sq(xx[idx]),rtol=1e-10,atol=1.e-10)
    return evaluate(xx,yy,v,par,qpool)
def bartlett(rng,n,k,D):
    # Independent sample covariance from k Gaussian units, in identity coordinates.
    a=np.zeros((n,D,D))
    i,j=np.tril_indices(D,-1)
    a[:,i,j]=rng.standard_normal((n,len(i)))
    a[:,np.arange(D),np.arange(D)]=np.sqrt(rng.chisquare(k-1-np.arange(D),size=(n,D)))
    return a/np.sqrt(k-1)
def gaussian(u,par,n,mult,src):
    # Share Gaussian sample means and trusted covariance across multipliers within a source and n.
    D=u.d
    out=np.empty((2,GAUSS,6))
    v=u.lam/mult
    scale=np.sqrt(v)
    for i in range(0,GAUSS,BATCH):
        rng=np.random.default_rng([GS,SOURCES.index(src),n,i//BATCH])
        xx=rng.standard_normal((BATCH,D))
        yy=rng.standard_normal((BATCH,D))*scale+np.sqrt(n)*u.b
        out[0,i:i+BATCH]=evaluate(xx,yy,v,par,par.pool_sq)
        L=bartlett(rng,BATCH,n,D)
        A=bartlett(rng,BATCH,mult*n,D)*scale[None,:,None]
        out[1,i:i+BATCH]=transformed(xx,yy,L,A@A.transpose(0,2,1),par,i==0)
    return out,0,0
def moments(values,n):
    D=values.shape[-1]
    mu=values[:,0]/n
    diag=values[:,1]/n
    cov=-mu[:,:,None]*mu[:,None,:]
    cov[:,np.arange(D),np.arange(D)]+=diag
    cov*=n/(n-1)
    # Rank-one downdate of a diagonal matrix. Missing contributions make the metric singular.
    ok=(diag>0).all(1)&((mu*mu/np.maximum(diag,1e-300)).sum(1)<1-1.e-13)
    return mu,cov,ok
def resampled(u,par,n,mult,src):
    dataset=SOURCES.index(src)
    out=np.full((2,R,6),np.nan)
    missT=missA=0
    v=u.lam/mult
    for j in range(R//BLOCK):
        with np.load(TEMP/f'd{dataset}_{j}.npz',allow_pickle=False) as data:
            # Each cached block was produced by draw.py, never read from the external source directory.
            trusted=data['trusted'][:,NS.index(n)]
            aux=data['aux'][:,CUTS.index(mult*n)]
        mx,T,ok=moments(trusted,n)
        my,F,goodA=moments(aux,n*mult)
        missT+=int((~ok).sum())
        missA+=int((~goodA).sum())
        x=(mx-u.theta)*np.sqrt(n)
        y=(my-u.theta)*np.sqrt(n)
        sl=slice(j*BLOCK,(j+1)*BLOCK)
        out[0,sl]=evaluate(x@u.W,y@u.W,v,par,par.pool_sq)
        L=np.linalg.cholesky(T[ok])
        out[1,sl][ok]=transformed(x[ok],y[ok],L,F[ok]/mult,par,j==0 or np.any(~goodA))
    return out,missT,missA
def proportion(k,N):
    p=k/N
    return p,math.sqrt(p*(1-p)/N)
def quantile_se(values,p):
    # Exact conditional empirical bootstrap distribution of a nearest-rank sample quantile.
    n=len(values)
    if n==0:return '',''
    k=math.ceil(p*n)
    val=values[k-1]
    if values[0]==values[-1]:return val,0.
    # Ties are retained. CDF of order-statistic rank j is I_(j/n)(k,n-k+1).
    low=max(1,int(k-12*math.sqrt(n*p*(1-p))-4))
    high=min(n,int(k+12*math.sqrt(n*p*(1-p))+4))
    cuts=np.arange(low-1,high+1)/n
    cdf=betainc(k,n-k+1,cuts)
    assert cdf[0]<1.e-11 and cdf[-1]>1-1.e-11
    mass=np.diff(cdf)
    x=values[low-1:high]
    mu=mass@x
    return val,math.sqrt(max(0.,mass@((x-mu)**2)))
def summarize(out,missT,missA,par,job,u,world):
    src,mult,n=job
    rows=[]
    for z,mode in enumerate(MODES):
        arr=out[z]
        valid=np.isfinite(arr[:,0])
        N=len(arr)
        assert valid.sum()==N-(missT if z else 0)
        assert np.isfinite(arr[valid]).all()
        baseline=arr[:,0]==1
        g=arr[:,3]==1
        for j,name in enumerate(METHODS):
            cover=arr[:,j]==1
            ratio=np.ones(N) if j==0 else np.where(g,par.inner_ratio,1.) if j==1 else arr[:,4]
            smaller=(ratio<1)&valid
            joint=smaller&cover
            valid_ratio=ratio[valid]
            nc=int(cover.sum())
            nv=int(valid.sum())
            gain=int((cover&~baseline).sum())
            loss=int((~cover&baseline).sum())
            diff=(gain-loss)/N
            sed=math.sqrt(max(0.,((gain+loss)/N-diff**2)/(N-1)))
            cov,se=proportion(nc,N)
            sm,sse=proportion(int(smaller.sum()),N)
            both,bse=proportion(int(joint.sum()),N)
            covered=np.sort(ratio[cover])
            med,mse=quantile_se(covered,.5)
            q95,qse=quantile_se(covered,.95)
            if name=='gated':assert np.array_equal(g,smaller)
            vc,vse=proportion(nc,nv)
            inum=int(g.sum()) if j==1 else ''
            pin,ise=proportion(inum,N) if j==1 else ('','')
            rows.append(dict(source=src,d=u.d,mult=mult,n=n,m=n*mult,B_W=np.linalg.norm(u.b)*np.sqrt(n),covariance=mode,
                method=name,world=world,draws=N,reported=nv,singular_trusted=missT if z else 0,singular_aux=missA if z else 0,
                covered=nc,coverage=cov,coverage_se=se,flag3=int(cov+3*se<.95),coverage_given_report=vc,coverage_given_report_se=vse,
                smaller=int(smaller.sum()),p_smaller=sm,p_smaller_se=sse,smaller_covered=int(joint.sum()),joint=both,joint_se=bse,
                inner=inum,p_inner=pin,p_inner_se=ise,mean_ratio=valid_ratio.mean(),mean_ratio_se=valid_ratio.std(ddof=1)/np.sqrt(nv),
                covered_median=med,covered_median_se=mse,covered_p95=q95,covered_p95_se=qse,
                gained_hits=gain,lost_hits=loss,paired_diff=diff,paired_se=sed,
                eligible=int(baseline.mean()>=.945) if world=='resample' else ''))
    return rows
def jobrun(job):
    start=time.monotonic()
    src,t,n=job
    par=calibration(src,t)
    u=FRAME[src]
    ans=[]
    for world,fn in [('resample',resampled),('gaussian',gaussian)]:
        out,mt,ma=fn(u,par,n,t,src)
        result=summarize(out,mt,ma,par,job,u,world)
        ans.extend(result)
        print(job,world,'seconds',round(time.monotonic()-start,2),'singular',mt,ma,'coverage',[(r['covariance'],r['method'],round(r['coverage'],6)) for r in result],flush=True)
        del out
    write(f'.sufficient/{src}_{t}_{n}_counts.csv',ans)
    return ans
def collect(rows):
    write('counts.csv',rows)
    pairs=[]
    for i in range(0,len(rows),12):
        for a,b in zip(rows[i:i+6],rows[i+6:i+12]):
            cols=['source','d','mult','n','m','B_W','covariance','method']
            assert all(a[k]==b[k] for k in cols)
            z={k:a[k] for k in cols}
            z['eligible']=a['eligible']
            for k in a:
                if k not in cols+['eligible','world']:
                    z[k]=a[k];z['gauss_'+k]=b[k]
            pairs.append(z)
    write('paired_results.csv',pairs)
    write('gated_results.csv',[z for z in pairs if z['method']=='gated'])
def main():
    global FRAME
    locked()
    FRAME={k:geometry(v) for k,v in sources().items()}
    checks=read('draw_hashes.csv')
    for z in checks:
        with np.load(TEMP/("d%s_%s.npz"%(z['dataset'],z['block'])),allow_pickle=False) as h:
            assert digest_arrays(h.values())==z['digest']
    print('Verified all draw hashes. Gaussian seed',GS,'nice',os.nice(0),'R',R,'GAUSS',GAUSS,flush=True)
    jobs=[(s,t,n) for s,t in DESIGNS for n in NS]
    # Interleave dimensions to balance the longer d=20 runs.
    jobs=sorted(jobs,key=lambda a:(a[1],a[2],a[0]),reverse=True)
    with ProcessPoolExecutor(4,mp_context=multiprocessing.get_context('fork')) as ex:
        groups=list(ex.map(jobrun,jobs))
    groups=sorted(groups,key=lambda g:(DESIGNS.index((g[0]["source"],g[0]["mult"])),g[0]["n"]))
    collect([z for g in groups for z in g])
    print('PASS',len(groups),'cells',flush=True)
if __name__=='__main__':main()

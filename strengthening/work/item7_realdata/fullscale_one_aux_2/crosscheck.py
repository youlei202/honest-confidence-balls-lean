"""Independent analytic checks of the Gaussian gate and pool, and a second resampling calculation."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import *
from draw import R,BLOCK,TEMP,CUTS,locked
from scipy.integrate import quad
def lookup(s,t,n,mode,method):
    res,=[z for z in rows if (z['source'],int(z['mult']),int(z['n']),z['covariance'],z['method'])==(s,t,n,mode,method)]
    return res
def quadnorm(w,mu,x):
    # Integrate the characteristic function of the exact squared Gaussian norm.
    scale=max(w)
    w=w/scale
    mu2=mu**2/scale
    x=x/scale
    def integrand(u):
        h=1-2j*u*w
        return np.exp(1j*u*(np.sum(mu2/h)-x)-.5*np.sum(np.log(h))).imag/u
    val,err=quad(integrand,0,750,epsabs=1e-10,epsrel=1e-10,points=[.001,.01,.05,.1,.25,.5,1.,2.,4.,8.,16.,32.,64.,128.,256.],limit=5000)
    assert err<1e-8
    return min(1.,max(0.,.5-val/np.pi))
def check_prediction(s,t,n,u,p):
    r2=u.lam/t
    b=np.sqrt(n)*u.b
    out=[]
    for m,col,pred in [('gated','p_smaller',quadnorm(1+r2,b,p.G)),
                       ('pool','coverage',quadnorm(r2/(1+r2),b/(1+r2),p.pool_sq))]:
        row=lookup(s,t,n,'known',m)
        obs=float(row['gauss_'+col])
        err=float(row['gauss_'+col+'_se'])
        reference_se=np.sqrt(pred*(1-pred)/int(row['gauss_draws']))
        assert abs(obs-pred)<5.5*reference_se+5/int(row['gauss_draws']),(s,t,n,m,pred,obs)
        out.append(dict(source=s,mult=t,n=n,test=m+'_'+col,quadrature=pred,simulated=obs,mcse=err,absolute_error=abs(obs-pred)))
    return out
def replay(s,t,n,u,p):
    # No estimated auxiliary matrix, no simultaneous eigendecomposition. Use the inverse
    # of a diagonal matrix minus a rank-one update for all trusted squared norms.
    dataset=SOURCES.index(s)
    counts=np.zeros((2,7),dtype=np.int64)
    for j in range(R//BLOCK):
        with np.load(TEMP/f'd{dataset}_{j}.npz',allow_pickle=False) as f:
            a=f['trusted'][:,NS.index(n)]
            b=f['aux'][:,CUTS.index(n*t)]
        x=a[:,0]/n
        y=b[:,0]/(n*t)
        for arm in [0,1]:
            if arm:
                mean=x
                diag=a[:,1]/n
                factor=n-1
            else:
                mean=np.broadcast_to(u.theta,x.shape)
                diag=np.broadcast_to(np.diag(u.T)+u.theta**2,x.shape)
                factor=n
            inv=1/np.maximum(diag,1.e-200)
            den=1-(mean**2*inv).sum(1)
            ok=(diag>0).all(1)&(den>1e-13)
            def norm2(z):
                return factor*((z*z*inv).sum(1)+((mean*inv*z).sum(1))**2/np.maximum(den,1.e-30))
            dist=norm2(y-x)
            gate=(dist<=p.G)&ok
            w=np.where(gate,p.w,p.a/np.maximum(p.a,dist))
            tr=(norm2(x-u.theta)<=p.q)&ok
            g=(norm2((1-w[:,None])*x+w[:,None]*y-u.theta)<=np.where(gate,p.k,p.q))&ok
            counts[arm]+=np.array([ok.sum(),tr.sum(),g.sum(),gate.sum(),(gate&g).sum(),(g&~tr).sum(),(tr&~g).sum()])
    for i,mode in enumerate(['known','estimated']):
        tr=lookup(s,t,n,mode,'trusted')
        g=lookup(s,t,n,mode,'gated')
        expect=[int(tr['reported']),int(tr['covered'])]+[int(g[k]) for k in ['covered','inner','smaller_covered','gained_hits','lost_hits']]
        np.testing.assert_array_equal(counts[i],expect)
    return counts
if __name__=='__main__':
    locked()
    rows=read('paired_results.csv')
    data=sources()
    out=[]
    for s,t in DESIGNS:
        u=geometry(data[s])
        p=calibration(s,t)
        for n in NS:
            out.extend(check_prediction(s,t,n,u,p))
            counts=replay(s,t,n,u,p)
            print(s,t,n,'matched alternative metric counts in both arms',counts.tolist(),flush=True)
    write('gaussian_gate_pool_check.csv',out)
    print('PASS',len(out),'analytic checks and 32 direct-metric replays')

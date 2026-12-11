"""Finite certificates for the d=L example, one process. Widths are squared."""
import argparse
import csv
from pathlib import Path

import numpy as np
from scipy.linalg import null_space
from scipy.optimize import root, brentq, minimize_scalar
from scipy.special import gammaln, multigammaln, erf, logsumexp
from scipy.stats import chi2

G = np.array([[1, .05, 0], [.05, .125, .025], [0, .025, .2]])
D = np.array([[-1., -1.], [1., 0.], [0., 1.]])
C = D.T @ G @ D
# The whitened observed rows have covariance identity.
a = np.linalg.inv(np.linalg.cholesky(C))
alpha = np.linalg.solve(G, np.ones(3))
s = 1 / sum(alpha)
alpha *= s
pair = [49/410, 1/6]
peak = 2.153209613

def pack(h):
    return np.array([h[0, 0], h[0, 1], h[1, 1]])
def mat(x):
    return np.array([[x[0], x[1]], [x[1], x[2]]])
def radial(h, b, j):
    v = a[:, j]
    z = v @ h @ v
    rr = np.sqrt(1 + 4*b*z)
    ang = (rr-1 + np.log(2/(rr+1)))/2
    rate = (np.trace(h)-2-np.linalg.slogdet(h)[1] + b*(v@v))/2 - ang
    g = (np.eye(2)-np.linalg.inv(h))/2-b/(1+rr)*np.outer(v, v)
    return rate, g
def state(i, target):
    j, k = 1-i, i
    def fn(x):
        h, b, w = mat(x[:3]), x[3], x[4]
        c = max(0, (a[:, k] @ h @ a[:, k] - a[:, k] @ a[:, k])/np.linalg.norm(a[:,k])**4)
        n, p = radial(h,b,j)
        m, q = radial(h,c,k)
        return np.r_[pack(p+w*q), n-target, m-target]
    start = np.r_[pack(a @ np.array([[2.8,-1.0],[-1.,3.5]]) @ a.T), 9., .8]
    sol = root(fn, start, tol=3e-12)
    if np.max(np.abs(fn(sol.x))) > 1e-10:
        raise ArithmeticError((sol.message, fn(sol.x)))
    h, b, w = mat(sol.x[:3]), sol.x[3], sol.x[4]
    c = (a[:, k] @ h @ a[:, k]-a[:, k] @ a[:, k])/np.linalg.norm(a[:, k])**4
    assert c>0 and w>0 and np.linalg.eigvalsh(h)[0]>0
    return h,b,c,w
def log_chi_sf(d,x):
    # Continued fraction for upper incomplete gamma (modified Lentz).
    p,y = d/2,x/2
    c = 1e200
    b = y+1-p
    inv = 1/b
    r = inv
    for it in range(1,2000):
        an = it*(p-it)
        b += 2
        inv = 1/(b + an*inv)
        c = b+an/c
        update = c*inv
        r *= update
        if abs(update-1) < 1e-15:
            break
    else:
        raise ArithmeticError("gamma continued fraction")
    return p*np.log(y)-y-gammaln(p)+np.log(r)
def chi_quant(d,logtail):
    return brentq(lambda x: log_chi_sf(d,x)-logtail,1.02*d,12*d,xtol=1e-11)
def upper(L,i,h,b,c,w):
    # Any one h < (nu-k+1)/L gives a valid pivot upper bound.
    k=3; nu=L-1
    def cost(t):
        lmg=t*L*k/2*(np.log(L/2)-1) - ((nu-t*L)*k/2+1)*np.log1p(-t)
        lmg+=multigammaln((nu-t*L)/2,k)-multigammaln(nu/2,k)
        return (L+lmg)/(L*t)
    opt=minimize_scalar(cost,bounds=(.1,(nu-k+1)/L-1e-10),method="bounded")
    cut=opt.fun
    U=cut*peak-(cut-1)*s
    j,k = 1-i,i
    # Competing selection uses K; tiny isotropic subtraction makes its
    # coefficient of the unknown length strictly negative.
    K=radial(h,c,k)[1]-1e-10*np.eye(2)
    Q=np.linalg.inv(np.eye(2)-2*K)
    assert a[:,k] @ K @ Q @ a[:,k] < -1e-12
    def cumul(K,b,j):
        Q=np.linalg.inv(np.eye(2)-2*K)
        return -.5*np.linalg.slogdet(np.eye(2)-2*K)[1]+b*(a[:,j]@K@Q@a[:,j])
    def logfac(K,b,j):
        # Exponential tilt with parameter 1. Fourier inversion gives a
        # uniform density bound; split the absolute CF integral at u0.
        lam,V=np.linalg.eigh(K)
        eta=lam/(1-2*lam)
        mx=max(abs(eta))
        noncentral=L*b*(V.T@a[:,j])**2/(1-2*lam)
        variance=2*np.sum((L+2*noncentral)*eta**2)
        # Inner Gaussian envelope, and outer Student tail split in half.
        a0=64/L
        inner=.5*(a0-np.log(2*np.pi*variance))
        outer=(-L*a0/8 + gammaln(L/8-.5)-gammaln(L/8)
               -.5*np.log(np.pi)-np.log(4*mx))
        return min(0.,np.logaddexp(inner,outer))
    def split(x):
        # For b>=x the negative tilt coefficient makes the mgf largest
        # at x, and the Fourier bound decreases in b. For b<=x use
        # a second tilt and the worst mgf endpoint and central CF.
        hi=cumul(K,x,k)+1+logfac(K,x,k)/L
        tmax=.5/np.linalg.eigvalsh(K)[-1] if np.linalg.eigvalsh(K)[-1]>0 else 10.
        def lo_at(t):
            return (max(cumul(t*K,0,k),cumul(t*K,x,k))+1+logfac(t*K,0,k)/L)/t
        lo=minimize_scalar(lo_at,bounds=(1+1e-10,tmax*(1-1e-8)),method="bounded").fun
        return max(hi,lo)
    threshold=minimize_scalar(split,bounds=(0,c),method="bounded").fun
    # In the nominal tail retain the known noncentrality in the CF.
    K2=-w*K
    lr= L*(w*threshold+cumul(K2,b,j)+1)+logfac(K2,b,j)
    if lr < -1e-6:
        residual=np.log(-np.expm1(lr))
        U=min(U,pair[i]*chi_quant(L,-L+residual)/L)
    return U,lr,cut

def hessian(h,b,j):
    base=np.eye(3)
    v=a[:,j]
    rr=np.sqrt(1+4*b*(v@h@v))
    vec=np.array([v@mat(x)@v for x in base])
    left=[np.linalg.solve(h,mat(x)) for x in base]
    return .5*np.array([[np.trace(e@f) for f in left] for e in left])+2*b*b/(rr*(1+rr)**2)*np.outer(vec,vec)

def cell_data(L,i,h,b,c,w,steps,first,last,audit=None):
    j,k=1-i,i
    hh=pack(h)
    def grad(vv,jj):
        gg=pack(radial(h,vv,jj)[1])
        gg[1]*=2
        return gg
    gn=grad(b,j)-grad(c,k)
    T=null_space(gn.reshape(1,3))
    g2=(hessian(h,b,j)+w*hessian(h,c,k))/(1+w)
    TR=T @ np.linalg.inv(np.linalg.cholesky(T.T@g2@T).T)
    V=np.column_stack([gn/(gn@gn*L),TR/L**.5])
    ext=np.array([10.,4.,4.])
    counts=np.array([steps, steps//2, steps//2])
    dx=2*ext/counts
    # omit tails, use only disjoint positive definite cells in the rectangle
    grid=[np.linspace(-ee+dd/2,ee-dd/2,nn) for ee,dd,nn in zip(ext,dx,counts)]
    grid[0]=grid[0][first:last]
    mids=np.stack(np.meshgrid(*grid,indexing='ij'),axis=-1).reshape(-1,3)
    center=hh+mids@V.T
    edges=V*dx/2
    # Frobenius perturbation bound.
    eH=sum(np.linalg.norm(mat(vv)) for vv in edges.T)
    lin=lambda v,u:np.array([v[0]*u[0],v[0]*u[1]+v[1]*u[0],v[1]*u[1]])
    aa,dd,ff=center.T
    lmin=(aa+ff-np.hypot(aa-ff,2*dd))/2
    det=aa*ff-dd**2
    good=(lmin>0)
    rel=np.zeros(len(center))
    for edge in edges.T:
        where=good
        tr=(ff[where]*edge[0]-2*dd[where]*edge[1]+aa[where]*edge[2])/det[where]
        rel[where]+=np.sqrt(np.maximum(0,tr**2-2*np.linalg.det(mat(edge))/det[where]))
    good &= rel<1
    hk=hh[0]*hh[2]-hh[1]**2
    lcc=L*np.log(L/2)-multigammaln(L/2,2)-L
    logcdir=gammaln(L/2)-gammaln((L-1)/2)-.5*np.log(np.pi)
    lpdf=[]; lens=[]; vz=[]
    for length,col in [(b,j),(c,k)]:
        v=a[:,col]; v2=v@v; zz=lin(v,v)
        z=center@zz
        dz=sum(abs(zz@edges))
        zlo=np.maximum(z-dz,1e-12); zhi=np.maximum(z+dz,zlo)
        good &= z-dz > 0
        rr=np.sqrt(1+4*length*np.maximum(z,0))
        ang=.5*(rr-1+np.log(2/(rr+1)))
        rate=(aa+ff-2-np.log(np.maximum(det,1e-100))+length*v2)/2-ang
        # Gradient of N at a cell center in packed (11,12,22) coordinates.
        div=np.maximum(det,1e-100)
        grad=np.column_stack([.5*(1-ff/div),dd/div,.5*(1-aa/div)])-length/(1+rr[:,None])*zz
        # Taylor upper bound for N at every point of this cell.
        rrlo=np.sqrt(1+4*length*zlo)
        increment=np.abs(grad@edges).sum(axis=1)+.25*(rel/np.maximum(1-rel,1e-12))**2
        increment+=length**2*dz**2/(rrlo*(1+rrlo)**2)
        # Uniform scalar prefactor lower bound by local integration around
        # the exact saddle of F(t)=eta*t + .5*log(1-t*t).
        def mode(zz):
            eta=np.sqrt(length*zz)
            return 2*eta/(1+np.sqrt(1+4*eta**2))
        tl,th=mode(zlo),mode(zhi)
        sigma=lambda t:(1-t*t)/np.sqrt(L*(1+t*t))
        # Partition the standardized saddle variable. On each subinterval,
        # use its least amplitude and the largest magnitude of second
        # derivative between the integration point and the saddle.
        sl=sigma(th); sh=sigma(tl)
        psum=np.zeros(len(center))
        for u0 in np.arange(-4.,4.,.5):
            u1=u0+.5
            lo=tl+u0*(sh if u0<0 else sl)
            hi=th+u1*(sh if u1>0 else sl)
            absmin=np.maximum(0,np.maximum(lo,-hi))
            absmax=np.maximum(th,np.maximum(np.abs(lo),np.abs(hi)))
            ok=absmax<1
            aa0=absmin[ok]; aa1=absmax[ok]
            kk=np.sqrt(L*(1+aa1*aa1))*sh[ok]/(1-aa1*aa1)
            psum[ok]+=((1-aa0*aa0)**(-1.5)*sl[ok]/kk*np.sqrt(np.pi/2)
                       *(erf(u1*kk/np.sqrt(2))-erf(u0*kk/np.sqrt(2))))
        logpf=logcdir+np.log(np.maximum(psum,1e-300))
        good &= psum>0
        detupper=det*(1+rel)**2
        ll=lcc-L*(rate+increment)-1.5*np.log(np.maximum(detupper,1e-100))+logpf
        lpdf.append(ll)
        # m=E(U_axis) lies between the positive roots of m*m+D*m/kappa=1
        # with D=d and D=d-1. Cov(U) <= (m/kappa)I.
        kaplo=L*np.sqrt(length*zlo); kaphi=L*np.sqrt(length*zhi)
        mean=lambda kap,n:2*kap/(n+np.hypot(n,2*kap))
        scale=alpha[col+1]*np.sqrt(length)
        lens.append((scale*mean(kaplo,L),scale*mean(kaphi,L-1)))
        vz.append(s/L+scale**2*2/((L-1)+np.hypot(L-1,2*kaplo)))
    zvec1,zvec2=lin(a[:,j],a[:,j]),lin(a[:,k],a[:,k])
    zvec12=lin(a[:,j],a[:,k])
    uppercross=center@zvec12+sum(abs(zvec12@edges))
    denlo=np.ones(len(center)); denhi=np.ones(len(center))
    for vv in (zvec1,zvec2):
        denlo*=np.maximum(1e-20,center@vv-sum(abs(vv@edges)))
        denhi*=np.maximum(1e-20,center@vv+sum(abs(vv@edges)))
    coshi=np.minimum(1,np.maximum(0,uppercross)/np.sqrt(denlo)+np.minimum(0,uppercross)/np.sqrt(denhi))
    (a0,a1),(b0,b1)=lens
    dist=np.sqrt(np.maximum(0,a0*a0+b0*b0-2*(np.maximum(0,coshi)*a1*b1+np.minimum(0,coshi)*a0*b0)))
    if audit is not None:
        # Return one cell near the contact for an independent precision check.
        row=np.argmin(np.linalg.norm(center-hh,axis=1))
        assert good[row]
        audit.extend((center[row].copy(), edges.copy(), [x[row] for x in lpdf]))
    logvol=np.log(abs(np.linalg.det(V)))+sum(np.log(dx))
    # Integral lower bound relative to e^-L for the equally weighted two-orbit prior.
    weights=np.exp(np.minimum(lpdf[0][good],lpdf[1][good])+L+logvol-np.log(2))
    return weights,dist[good],np.maximum(*vz)[good]

def two_radius(L,i,h,b,c,w,steps):
    batch=max(1,24000//(steps//2)**2)
    parts=[cell_data(L,i,h,b,c,w,steps,first,min(steps,first+batch))
           for first in range(0,steps,batch)]
    wt,dist,var=map(np.concatenate,zip(*parts))
    p=.01
    perp=s*chi2.ppf(p,L-1)/L
    def lower_failure(r2):
        gap=np.maximum(0,dist/2-np.sqrt(max(0,r2-perp)))
        return wt@np.maximum(0, gap**2/(var+gap**2)-p)
    l0=lower_failure(perp)
    if l0<=1.00001:
        return 0.,l0
    return brentq(lambda x:lower_failure(x)-1.00001,perp,4.,xtol=1e-10),l0

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--steps",type=int,default=96)
    parser.add_argument("--levels",nargs="+",type=int,default=[80,320,1280,5120,20480])
    parser.add_argument("--z",nargs="+",type=float,default=[-1,1,2,3,4,6])
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    writer=csv.writer(args.out.open("w") if args.out else __import__("sys").stdout)
    writer.writerow("i,L,z,B,b_alt,root_w,singleton,two_orbit,upper,log_classifier_ratio,cutoff,max_failure_ratio".split(","))
    for i in range(2):
        for L in args.levels:
            low=s*chi_quant(L,-L)/L
            for z in args.z:
                h,b,c,w=state(i,1-(z+.5*np.log(L))/L)
                up,logratio,cut=upper(L,i,h,b,c,w)
                if z>=1:
                    two,l0=two_radius(L,i,h,b,c,w,args.steps)
                else:
                    two,l0=0.,0.
                writer.writerow([i+1,L,z,b,c,w,low,two,up,logratio,cut,l0])

if __name__=="__main__":
    main()

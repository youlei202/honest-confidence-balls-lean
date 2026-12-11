"""Validate the selected rules. Floating point, no directed rounding."""
from common import *
from calibrate import parts,prob
from scipy.special import roots_legendre
from scipy.integrate import quad
from math import sqrt,exp,pi
def joint(r,G,w,k,N):
    # Integrate s = ||Y-theta|| under zero bias, then X's first coordinate z.
    # Split z at the two sphere endpoints and at their intersection.
    v=WChi(r*r)
    top=max(r)*sqrt(stats.chi2.isf(1.e-15,len(r)))
    g,weights=roots_legendre(N)
    s=(1+g)*top/2
    f=stats.chi2.pdf(s[:,None]**2/v.beta,v.df)@v.w*2*s/v.beta
    h=w/(1-w)
    L=np.maximum(s-sqrt(G),-h*s-sqrt(k)/(1-w))
    R=np.minimum(s+sqrt(G),-h*s+sqrt(k)/(1-w))
    M=np.clip((k/(1-w)**2-G+s*s*(1-h*h))/(2*s*(1+h)),L,R)
    assert np.all(L<R)
    def term(l,r):
        z=(l+r)[:,None]/2+(r-l)[:,None]/2*g
        cap=np.minimum(G-(s[:,None]-z)**2,k/(1-w)**2-(z+h*s[:,None])**2)
        return (stats.norm.pdf(z)*prob(len(v.v),cap)@weights)*(r-l)/2
    return float((term(L,M)+term(M,R))@(f*weights)*top/2),float(f@weights*top/2)
def direct(s,d,G,w,k,a,c2):
    # Different integration routine, scalar z and scipy adaptive quadrature.
    # Use S as the unknown in the outer quadratic.
    def solve(z):
        u=s-z
        L=G-u*u
        inner=min(L,(k-((1-w)*z+w*s)**2)/(1-w)**2)
        C=c2+2*a-z*z
        H=a*a+2*a*s*u
        rad=(C+u*u)**2-4*H
        extra=0.
        if rad>0:
            top=(C-u*u+sqrt(rad))/2
            bot=max(L,(C-u*u-sqrt(rad))/2)
            extra=max(0,prob(d,top)-prob(d,bot))
        return (prob(d,inner)+extra)*exp(-z*z/2)/sqrt(2*pi)
    cuts=[s-sqrt(G),s+sqrt(G),(-sqrt(k)-w*s)/(1-w),(sqrt(k)-w*s)/(1-w)]
    if s:
        h=w/(1-w)
        cuts.append((k/(1-w)**2-G+s*s*(1-h*h))/(2*s*(1+h)))
    return quad(solve,-9,9,epsabs=2e-10,epsrel=2e-10,points=[v for v in cuts if -9<v<9],limit=500)[0]
def cell_lower(lo,hi,zstep,d,G,w,k,a,c2):
    # Lower envelope on a rectangle in (s,z), integrating independent S exactly by chi-square CDF.
    # The uncounted z tails, the indeterminate gate region and any uncovered cell pieces earn zero.
    grid=np.linspace(-8,8,int(np.ceil(16/zstep))+1)
    z0,z1=grid[:-1],grid[1:]
    mass=special.ndtr(z1)-special.ndtr(z0)
    out=[]
    for l,h in zip(lo[:,None],hi[:,None]):
        u0,u1=l-z1,h-z0
        Umin=np.maximum(0,np.maximum(u0,-u1))**2
        Umax=np.maximum(u0*u0,u1*u1)
        C=c2+2*a-np.maximum(z0*z0,z1*z1)
        H=a*a+2*a*np.maximum(l*u1,h*u1)
        U=np.where(H>=0,Umin,Umax)
        rad=np.sqrt(np.maximum(0,(C+U)**2-4*H))
        bot=np.maximum(G-Umin,(C-U-rad)/2)
        top=(C-U+rad)/2
        inner=np.minimum(G-Umax,(k-np.maximum(((1-w)*z0+w*l)**2,((1-w)*z1+w*h)**2))/(1-w)**2)
        out.append(mass@(prob(d,inner)+np.maximum(0,prob(d,top)-prob(d,bot))))
    return np.array(out)
def envelope(p,d,q,G,w,k,a,c2):
    # For s >= tail and ||X-theta||<=sqrt(q), outer surely selected and shift <= c-sqrt(q).
    # Small guard makes both inequalities strict.
    tail=sqrt(q)+max(sqrt(G),a/(sqrt(c2)-sqrt(q)))+.01
    # Coarse away from the gate. Subdivide only a cell that does not clear the level.
    edges=np.r_[np.linspace(0,10,201),np.geomspace(10,tail,101)[1:]] if tail>10 else np.linspace(0,tail,201)
    lo,hi=edges[:-1],edges[1:]
    boxes=[]
    for depth in range(10):
        step=.025/2**depth
        lb=cell_lower(lo,hi,step,d,G,w,k,a,c2)
        ok=lb>=p+.00005
        boxes.extend(zip(lo[ok],hi[ok],lb[ok],np.repeat(step,ok.sum())))
        if np.all(ok):break
        l,h=lo[~ok],hi[~ok]
        mid=(l+h)/2
        lo,hi=np.r_[l,mid],np.r_[mid,h]
    assert np.all(ok),(p,d,lb.min(),lo[lb.argmin()])
    boxes.sort()
    assert boxes[0][0]==0 and boxes[-1][1]==tail and all(x[1]==y[0] for x,y in zip(boxes,boxes[1:]))
    return boxes,tail
def check(job):
    key,level=job
    _,_,r,_,_=load(key)
    d=len(r)
    p,J,H,P=levels(level)
    par=params(key,level)
    G,w,k,a,c2,q=[par[n] for n in ['G','w','k','a','c2','q']]
    joint1,mass1=joint(r,G,w,k,384)
    joint2,mass2=joint(r,G,w,k,768)
    assert abs(mass2-1)<1e-10 and abs(joint1-joint2)<2e-7
    assert joint2>=par['joint_lb']-1e-9 and joint2>=J
    s=np.r_[np.arange(0,12.001,.025),[14.,16.,20.,24.,30.,50.,100.]]
    I,O=parts(d,s,G,w,k,a,c2,1024)
    i=(I+O).argmin()
    # Refine every near-minimal local minimum of the compact profile.
    candidates=[j for j in range(1,len(s)-1) if I[j]+O[j]<=min(I[j-1]+O[j-1],I[j+1]+O[j+1]) and I[j]+O[j]<I[i]+O[i]+.0001]
    checkfn=lambda x:direct(x,d,G,w,k,a,c2)
    m,smin=min([(checkfn(s[i]),s[i])]+[(t.fun,t.x) for j in candidates for t in [optimize.minimize_scalar(checkfn,bounds=(s[j-1],s[j+1]),method='bounded',options={'xatol':1e-7})]])
    I2,O2=parts(d,smin,G,w,k,a,c2,3072)
    assert m>=p and abs(m-I2[0]-O2[0])<5e-6
    boxes,tail=envelope(p,d,q,G,w,k,a,c2)
    info=dict(config=key,level=level,d=d,grid_min=(I+O)[i],grid_s=s[i],refined_min=m,refined_s=smin,gauss_at_refined=I2[0]+O2[0],
              joint384=joint1,joint768=joint2,mass768=mass2,joint_bound=par['joint_lb'],compact_lower=min(z[2] for z in boxes),tail_start=tail,cells=len(boxes))
    print(info,flush=True)
    return (info,[dict(config=key,level=level,s_conditional=x,inner_covered=y,outer_covered=z,total=y+z) for x,y,z in zip(s,I,O)],
            [dict(config=key,level=level,s_lo=l,s_hi=h,lower=b,z_step=step) for l,h,b,step in boxes])
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    import multiprocessing
    with ProcessPoolExecutor(4,mp_context=multiprocessing.get_context('fork')) as ex:
        results=list(ex.map(check,[(key,l) for l in LEVELS for key in CONFIGS]))
    write('quadrature_summary.csv',[r[0] for r in results])
    write('quadrature_profile.csv',[v for r in results for v in r[1]])
    write('conditional_bounds.csv',[v for r in results for v in r[2]])

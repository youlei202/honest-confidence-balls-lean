"""Numerical constrained search in the item-1 gated family.
G is in physical difference units. Search constraints target .9525.
The stationary branch is followed in epsilon, then checked by fresh searches.
"""
import time
from model import *
from scipy.optimize import root, minimize, minimize_scalar
from calibrate_grid import WEIGHTS
FAST=(10,8,12)
FINE=(14,10,16)
CHECK=(18,14,20)
def stationary(q,e,start,fix=None,order=FAST):
    # variables are log w, G, radius and least favourable length.
    # At binding H and J, their gradients in (log w, G) are antiparallel.
    w,G,r,s=start
    def f(x):
        if fix is None: y,g,R,t=x
        else: y=np.log(fix);g,R,t=x
        if abs(y)>10 or y>.5 or g<1 or R<1.16 or R>5.89 or t<0:
            return np.full(len(x),1e2)
        a=np.exp(y)
        def j(u,v):return q.joint(e,u,v,R,order=order)
        def h(u,v):return q.H(t,u,v,R,order=order)
        z=.00015
        Hm,H,Hp=q.H([t-z,t,t+z],a,g,R,order=order)
        J=j(a,g)
        ans=[(J-TARGET)*100,(H-TARGET)*100,(Hp-Hm)/(.02*z)]
        if fix is None:
            wm,wp=a*np.exp(-z),a*np.exp(z)
            Jy=(j(wp,g)-j(wm,g))/(2*z);Jg=(j(a,g+z)-j(a,g-z))/(2*z)
            Hy=(h(wp,g)-h(wm,g))/(2*z);Hg=(h(a,g+z)-h(a,g-z))/(2*z)
            ans.append(100*(Jy*Hg-Jg*Hy)/max(.0002,np.hypot(Jy,Jg)))
        return np.array(ans)
    x0=np.array([np.log(w),G,r,s] if fix is None else [G,r,s])
    sol=root(f,x0,options={'xtol':1.e-9,'eps':1.e-11,'maxfev':110,'factor':.2})
    out=sol.x
    vals=(np.exp(out[0]) if fix is None else fix,*out[-3:])
    if np.max(np.abs(sol.fun))>2.e-6 or vals[0]>1 or vals[1]<q.gateq(e)-1.e-6:
        raise ValueError((e,start,vals,sol.fun))
    return np.array(vals)
def probe(q,e,rule,order=FAST,spacing=.32):
    w,G,r,s=rule
    x=np.linspace(e,G+3.8,2+math.ceil((G+3.8-e)/spacing))
    y=q.H(x,w,G,r,order=order)
    k=int(np.argmin(y))
    u=minimize_scalar(lambda t:q.H(t,w,G,r,order=order),bounds=(x[max(0,k-1)],x[min(k+1,len(y)-1)]),
                      method='bounded',options={'xatol':1e-5})
    return min((u.fun,u.x),(y[k],x[k]))
def slsqp(q,e,seed=None,fix=None,order=FAST):
    # Solve an exchange approximation: insert the worst missing length after
    # each finite constrained search, then polish all active constraints.
    g0=q.gateq(e)
    if seed is None:
        w0=min(.31,1.15*q.a/(e+3)**2)
        seed=(w0,g0+min(1.4,.05+.09*e),q.tr*min(1.004,1-.45*w0),g0+.8)
    w0,g,r,s=seed
    def unpack(z):return (np.exp(z[0]) if fix is None else fix,z[-2],z[-1])
    x=np.array([np.log(w0),g,r] if fix is None else [g,r])
    bounds=([(-9.,0.)] if fix is None else [])+[(g0,g0+10.),(.49*q.tr,min(5.85,1.26*q.tr))]
    offsets=np.unique(np.r_[[-3.,-2.,-1.,0.,1.,2.,3.],s-g])
    def constraint(z):
        u,v,R=unpack(z)
        return 100*(np.r_[q.joint(e,u,v,R,order=order),q.H(v+offsets,u,v,R,order=order)]-TARGET)
    for it in range(6):
        res=minimize(lambda x: x[-1],x,method='SLSQP',bounds=bounds,
                     constraints={'type':'ineq','fun':constraint},
                     options={'ftol':2e-9,'maxiter':65,'eps':2.e-6})
        x=res.x
        w,g,r=unpack(x)
        val,s=probe(q,e,(w,g,r,0),order)
        if val>TARGET-1e-8 or r>q.c+.005:break
        offsets=np.r_[offsets,s-g]
    out=np.array([w,g,r,s])
    if q.joint(e,w,g,r,order=order)<TARGET-.00001 or val<TARGET-.00001:
        raise ValueError(('unresolved SLSQP',e,out,val,res.message))
    return out
def walk(q,e,guess,fix=None,order=FAST):
    try:
        out=stationary(q,e,guess,fix,order)
        m,s=probe(q,e,out,order)
        if m<TARGET-2e-7 or abs(s-out[3])>.05:raise ValueError(('different minimum',m,s))
    except ValueError:
        out=slsqp(q,e,guess,fix,order)
        out=stationary(q,e,out,fix,order)
    return out
if __name__=='__main__':
    for tag in sys.argv[1:]:
        q=Quad(tag)
        seed=np.array((.265,4.13,3.04,5.15) if tag=='B' else (.31,4.5,3.2,5.62))
        t=time.monotonic()
        prev=None
        for e in np.arange(0,34.01,.5):
            z=walk(q,e,seed)
            print(tag,e,*np.round(z,7),round(z[2]/q.tr,8),round(time.monotonic()-t,2),flush=True)
            if z[2]>1.001*q.tr:break
            seed=z+(z-prev) if prev is not None else z
            prev=z


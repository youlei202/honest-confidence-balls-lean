"""Floating-point rectangle bounds conditional on Y. Tail constants for the d=12 and d=20 specializations."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from calibration import *
def run(job):
    src,t=job
    D,Q,A0,A=constants(src)
    p=calibration(src,t)
    assert p.q==p.c2==Q and p.k<Q and p.G>p.a and p.a<A0
    assert p.joint0>.9501 and p.compact_min>.9501
    edges=np.linspace(0,20,401)
    lo,hi=edges[:-1],edges[1:]
    boxes=[]
    for depth in range(11):
        step=.025/2**depth
        lb=cell_lower(lo,hi,step,D,p.G,p.w,p.k,p.a,Q)
        ok=lb>.9501
        boxes.extend(zip(lo[ok],hi[ok],lb[ok],np.repeat(step,ok.sum())))
        if np.all(ok):break
        l,h=lo[~ok],hi[~ok]
        mid=(l+h)/2
        lo,hi=np.r_[l,mid],np.r_[mid,h]
    assert np.all(ok),(job,lb.min(),lo[lb.argmin()])
    boxes.sort()
    assert boxes[0][0]==0 and boxes[-1][1]==20 and all(x[1]==y[0] for x,y in zip(boxes,boxes[1:]))
    K=A*(D-2-A/2)*np.exp(-Q/2)*(Q/2)**(D/2)/special.gamma(D/2+1)
    M=100000.
    rem=16*100**4/(M*M-100**2)
    gate=np.exp(-.5*(20-sqrt(p.G))**2)
    assert sqrt(p.G)<9 and K-rem>1 and gate*M*M<1
    rec=dict(source=src,mult=t,compact_cells=len(boxes),compact_min_lower=min(b[2] for b in boxes),gate_at_20_bound=gate,K=K,M=M,tail_remainder_factor=rem)
    print(rec,flush=True)
    return rec,[dict(source=src,mult=t,s_lo=l,s_hi=h,lower=lb,z_step=step) for l,h,lb,step in boxes]
if __name__=='__main__':
    with ProcessPoolExecutor(4,mp_context=multiprocessing.get_context('fork')) as ex:
        results=list(ex.map(run,DESIGNS))
    write('cap_checks.csv',[v[0] for v in results])
    write('conditional_envelopes.csv',[z for v in results for z in v[1]])

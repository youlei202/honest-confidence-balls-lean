"""Recheck selected rules with distinct integration orders and direct nc-chi-square
probabilities. Deterministic interpolation and analytic tail reductions are explained
in REPORT.md. All numerical anchors are double precision, not outward-rounded."""
from optimize_rules import *
def direct(q,s,w,G,r,n=24,which=3):
    # Reverse the nesting. Integrate u first. For the part intersecting the gate,
    # u=(G/L)sin(t) removes the square-root edge in the axial endpoints.
    d=q.d
    def panels(a,b,k):
        x,y=nodes(n)
        h=(b-a)/k
        return (a+h*(np.arange(k)[:,None]+.5+.5*x)).ravel(),np.tile(.5*h*y,k)
    umax=G/q.L
    stop=np.arcsin(min(11/umax,1))
    t,m=panels(0.,stop,math.ceil(umax*stop/1.6))
    us=umax*np.sin(t); ms=m*umax*np.cos(t)
    if umax<11:
        extra,mm=panels(umax,11,math.ceil((11-umax)/1.6))
        us=np.r_[us,extra];ms=np.r_[ms,mm]
    ms*=stats.chi.pdf(us,d-1)
    dz=np.sqrt(np.maximum(0.,G**2-(us*q.L)**2))
    start=(-s-dz)/q.L;end=(-s+dz)/q.L
    start=np.clip(start,-8.,8.);end=np.clip(end,-8.,8.)
    # Different panel boundaries and direct scipy CDF; no interpolation table.
    result=np.zeros(2)
    x,y=nodes(n)
    for b,lo,hi in [(0,start,end),(1,np.full_like(us,-8.),start),(1,end,np.full_like(us,8.))]:
        if not (which & (1<<b)):continue
        k=np.ceil((hi-lo)/.9).astype(int)
        if k.sum()==0:continue
        i=np.repeat(np.arange(len(k)),k)
        h=(hi-lo)[i]/k[i]
        j=np.arange(len(i))-(np.cumsum(k)-k)[i]
        z=lo[i,None]+h[:,None]*(j[:,None]+.5+.5*x)
        mass=(ms[i]*h*.5)[:,None]*y*np.exp(-z*z/2)/np.sqrt(2*np.pi)
        z=z.ravel();mass=mass.ravel()
        axial=s+q.L*z;perp=np.repeat(us[i],n)*q.L
        omega=w if not b else np.minimum(1.,q.a/(axial**2+perp**2))
        M=np.hypot(q.l*s+(omega-q.l)*axial,(omega-q.l)*perp)
        radius=q.c if b else r
        keep=np.abs(M-radius)<10*q.sig
        result[b]+=mass[M<=radius-10*q.sig].sum()+np.dot(mass[keep],
            stats.ncx2.cdf((radius/q.sig)**2,d,(M[keep]/q.sig)**2))
    return result
def verify(tag):
    q=Quad(tag,rs=48,ts=64)
    rows=[];summary=[];alt=[]
    for family,path in [('free','curve_'),('item1_weights','item1_weights_')]:
        for i,row in enumerate(read(path+tag+'.csv')):
            e,w,G,r,s=map(float,[row[k] for k in ('epsilon','weight','gate_length','r_inner','H_trough_s')])
            # Inside [0,e], H>=J>=J(e). At and past S the reference-sphere
            # tail argument applies. The gaps between anchors use Holder.
            S=G+3.85*q.L
            x=np.unique(np.r_[np.linspace(e,S,math.ceil((S-e)/(.40*q.q))+1),s])
            x=x[(x>=e)&(x<=S)]
            y=q.H(x,w,G,r,order=FINE)
            yf=q.H(x,w,G,r,order=CHECK)
            J=q.joint(e,w,G,r,order=CHECK)
            fail=1-yf
            upper=np.maximum(fail[:-1],fail[1:])*np.exp(np.diff(x)**2/(8*q.q**2))
            hlow=1-upper.max()
            gate=q.gateprob(S,G)
            tail=TARGET+ETA-gate
            assert min(J,hlow,tail)>.9505
            for a,b,v in zip(x,yf,np.r_[1-upper,np.nan]):
                rows.append(dict(aux=tag,family=family,epsilon=e,bias=a,H=b,
                                 H_to_next_lower_float=v if np.isfinite(v) else ''))
            hstar,t=probe(q,e,[w,G,r,s],order=CHECK,spacing=.15)
            rawJ=direct(q,e,w,G,r,which=1)[0]
            rawH=direct(q,s,w,G,r).sum()
            line=dict(aux=tag,family=family,epsilon=e,grid_n=len(x),J=J,min_anchor=min(yf),
                      min_refined=hstar,min_at=t,H_chord_lower_float=hlow,tail_start=S,tail_gate=gate,
                      tail_lower=tail,order_diff=max(abs(y-yf)),direct_J=rawJ,direct_H=rawH,
                      direct_J_diff=abs(J-rawJ),direct_H_diff=abs(q.H(s,w,G,r,order=CHECK)-rawH))
            summary.append(line)
            if i%10==0:print('verified',family,e,line,flush=True)
            assert max(line['order_diff'],line['direct_J_diff'],line['direct_H_diff'])<2e-6,line
            # A second route to the constrained minimum, seeded away from
            # the continuation solution, at several points along the curve.
            if family=='free' and (e in (0.,1.,3.,5.,8.,12.,16.,20.,24.,28.,30.,34.) or
                    e==float(read('crossing_'+tag+'.csv')[0]['last_hundredth'])):
                for factor,gadd in [(.6,.65),(1.55,-.35)]:
                    seed=[w*factor,max(q.gateq(e)+.015,G+gadd),min(q.c,r*1.04),s+.35]
                    try:
                        sol=slsqp(q,e,seed,order=FAST)
                        solution=walk(q,e,sol,order=FINE)
                        diff=solution[2]/q.tr-r/q.tr
                        alt.append(dict(aux=tag,epsilon=e,start_factor=factor,gate_add=gadd,
                            polished_ratio=solution[2]/q.tr,ratio_diff=diff,status='ok'))
                        assert diff>=-1.e-6
                    except ValueError as err:
                        alt.append(dict(aux=tag,epsilon=e,start_factor=factor,gate_add=gadd,
                            polished_ratio='',ratio_diff='',status=str(err)))
    save('anchors_'+tag+'.csv',rows)
    save('verification_'+tag+'.csv',summary)
    save('multistart_'+tag+'.csv',alt)
    print('summary',len(summary),len(rows), min(x['H_chord_lower_float'] for x in summary),
          min(x['tail_lower'] for x in summary),max(x['order_diff'] for x in summary),
          max(x['direct_H_diff'] for x in summary),max(x['direct_J_diff'] for x in summary),
          'second search',len(alt),sum(a['status']=='ok' for a in alt),flush=True)
if __name__=='__main__':verify(sys.argv[1])


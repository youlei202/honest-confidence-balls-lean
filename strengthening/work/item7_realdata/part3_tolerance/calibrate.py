"""Finite, slackened 95% illustration. Output a continuous-weight search and
a comparison using the weights from item 1. No benchmark enters calibration."""
from optimize_rules import *
import platform, scipy
def record(q,e,rule,base,jump):
    w,G,r,s=rule
    w0,G0,r0,_=base
    return dict(aux=q.tag,d=q.d,epsilon=e,weight=w,gate_length=G,gate_T=(G/q.L)**2,r_inner=r,kappa=r*r,
        trusted=q.tr,outer=q.c,a=q.a,ratio=r/q.tr,H_trough_s=s,H_trough=q.H(s,w,G,r,order=CHECK),
        J_at_epsilon=q.joint(e,w,G,r,order=CHECK),fixed_J=q.joint(e,w0,G0,r0,order=CHECK),
        fixed_ratio=(r0 if e<=jump else q.c)/q.tr,below_trusted=int(r<q.tr))
def run(tag):
    q=Quad(tag,rs=36,ts=48)
    print('environment',platform.python_version(),np.__version__,scipy.__version__,os.nice(0),HASH,flush=True)
    print('parameters',q.tag,q.d,q.q,q.L,q.tr,q.c,q.a,q.a0,flush=True)
    seed=np.array((.265,4.13,3.04,5.15) if tag=='B' else (.31,4.5,3.2,5.62))
    cache={}
    grid=sorted(set(np.round(np.r_[np.arange(0,2.001,.1),np.arange(2,8.001,.25),np.arange(8,34.001,.5)],8)))
    def refine(e):
        if e not in cache:
            nearest=cache[min(cache,key=lambda x:abs(x-e))] if cache else seed
            st=walk(q,e,nearest,order=FAST)
            cache[e]=walk(q,e,st,order=FINE)
        return cache[e]
    for e in grid:
        rule=refine(e)
        if round(e,4)%2==0:print('track',e,*rule,rule[2]/q.tr,flush=True)
    zero=cache[0]
    jump=optimize.brentq(lambda x:q.joint(x,*zero[:3],order=CHECK)-LEVEL,0,1.5,xtol=2.e-11)
    lo=max(x for x in grid if cache[x][2]<q.tr)
    crossing=optimize.brentq(lambda e:refine(e)[2]/q.tr-1,lo,lo+.5,xtol=2.e-8)
    last=math.floor(crossing*100)/100
    grid=sorted(set(grid+[round(last+j/100,2) for j in range(-4,6)]+[round(jump,4)-.0001,round(jump,4)+.0001]))
    rows=[record(q,e,refine(e),zero,jump) for e in grid]
    for row in rows:
        assert min(row['J_at_epsilon'],row['H_trough'])>TARGET-2.e-7 and row['r_inner']<q.c
    assert min(np.diff([a['ratio'] for a in rows]))>=-2e-9
    assert max(a['epsilon'] for a in rows if a['below_trusted'])==last
    save('curve_'+tag+'.csv',rows)
    save('crossing_'+tag+'.csv',[dict(aux=tag,d=q.d,ratio_zero=zero[2]/q.tr,fixed_last_epsilon=jump,
        fixed_outer_ratio=q.c/q.tr,crossing=crossing,last_hundredth=last,ratio_last=refine(last)[2]/q.tr,
        next_hundredth=round(last+.01,2),ratio_next=refine(round(last+.01,2))[2]/q.tr,
        q=q.q,q_min=min(q.ratios),a0=q.a0,a=q.a,trusted=q.tr,outer=q.c,coverage_target=TARGET,
        joint_target=TARGET,reference_target=TARGET+ETA)])
    print('crossing',tag,crossing,last,refine(last)[2]/q.tr,'fixed',jump,flush=True)
    # Auxiliary comparison. At each weight follow the same active equations.
    # Once the radius exceeds c, the fixed zero rule supplies the outer radius.
    restricted(q,refine,tag)
def restricted(q,refine,tag):
    rows=[];failed=[];screened=[]; prev={}
    # Use the same slack, gate parameterization and outer rule in both searches.
    def best(e):
        free=refine(e)
        candidates=[]
        for w in sorted(WEIGHTS,key=lambda w:abs(w-free[0])):
            if q.pooled(e,w,q.c)<TARGET-1e-8:continue
            old=prev.get(w,free)
            # Correct the old physical gate and trough when epsilon advances.
            start=np.copy(old)
            start[1]=max(start[1],q.gateq(e)+.005)
            start[3]=max(start[3],start[1]-.7)
            try:
                test=stationary(q,e,start,w,FAST)
                val,s=probe(q,e,test)
                if val<TARGET-1e-6 or abs(s-test[3])>.1:raise ValueError('profile')
            except ValueError:
                try: test=walk(q,e,free,w,FAST)
                except ValueError as ex:
                    # Every feasible gate contains {||Y'-X||<=gateq(e)}.
                    # Even at r=c, its unavoidable inner misses can exclude w.
                    gmin=q.gateq(e)
                    x=gmin+np.arange(-1,3.01,.2)
                    misses=q.gateprob(x,gmin)-q.parts(x,w,gmin,q.c,1,order=CHECK)[:,0]
                    k=int(misses.argmax())
                    if misses[k] > 1-TARGET+1.e-5:
                        screened.append(dict(aux=tag,epsilon=e,w=w,s=x[k],G_min=gmin,
                                             inner_miss_at_outer=misses[k]))
                    else:
                        failed.append(dict(aux=tag,epsilon=e,w=w,reason=str(ex)))
                    continue
            prev[w]=test
            candidates.append(test)
        if not candidates:raise ValueError(('no restricted candidates',e))
        result=min(candidates,key=lambda z:z[2])
        return walk(q,e,result,result[0],FINE)
    for e in np.arange(0,9.1,.5):
        z=best(e)
        if e==0:
            base=z
            jump=optimize.brentq(lambda x:q.joint(x,*base[:3],order=CHECK)-LEVEL,0,1.5)
        if z[2]<q.c:rows.append(record(q,e,z,base,jump))
        if z[2]>=q.tr:
            assert z[0]==.20
            break
    def at(x):
        return walk(q,x,z,.2,FINE)
    cr=optimize.brentq(lambda x:at(x)[2]-q.tr,e-.5,e,xtol=1e-8)
    last=math.floor(cr*100)/100
    for u in [last,round(last+.01,2)]:
        v=best(u)
        assert v[0]==.20
        rows.append(record(q,u,v,base,jump))
    save('item1_weights_'+tag+'.csv',sorted(rows,key=lambda x:x['epsilon']))
    print('restricted',tag,base[2]/q.tr,jump,cr,last,'unresolved trials',len(failed),flush=True)
    if screened:save('excluded_'+tag+'.csv',screened)
    if failed:save('unresolved_'+tag+'.csv',failed)
    save('item1_weights_crossing_'+tag+'.csv',[dict(aux=tag,ratio_zero=base[2]/q.tr,
        fixed_last_epsilon=jump,crossing=cr,last_hundredth=last,unresolved=len(failed))])
if __name__=='__main__':run(sys.argv[1])


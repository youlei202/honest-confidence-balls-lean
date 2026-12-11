"""Observed data only. Enforce simulation eligibility before computing centres or radii."""
from common import *
from itertools import product
def boxnorm(lo,hi):
    return (np.linalg.norm(np.maximum(0,np.maximum(lo,-hi))),np.linalg.norm(np.maximum(np.abs(lo),np.abs(hi))))
def refine(lo,hi,y,v,P,depth=0):
    # Bisect an inconclusive rounding box. Bound the signed distance on each child.
    a,G=P['a'],P['G']
    t0,t1=boxnorm(y-hi,y-lo)
    intervals=[]
    if t0*t0<=G:intervals.append((P['w'],P['w'],np.sqrt(P['k'])))
    if t1*t1>G:intervals.append((a/t1**2,a/max(t0*t0,G),np.sqrt(P['c2'])))
    enclosure=[]
    for u0,u1,R in intervals:
        bound=np.stack([raw+u*(y-raw) for u in [u0,u1] for raw in [lo,hi]])
        enclosure.append(np.array(boxnorm(bound.min(0)-v,bound.max(0)-v))-R)
    l,h=min(b[0] for b in enclosure),max(b[1] for b in enclosure)
    if l>0 or h<=0 or depth>=24:
        return l,h
    j=(hi-lo).argmax()
    bot,top=lo.copy(),hi.copy()
    bot[j]=top[j]=(lo[j]+hi[j])/2
    L=refine(lo,top,y,v,P,depth+1)
    H=refine(bot,hi,y,v,P,depth+1)
    return min(L[0],H[0]),max(L[1],H[1])
def run():
    checks=read('screen_summary.csv')
    quad=read('quadrature_summary.csv')
    output=[]; centres=[]; comparison=[]; selected=[]
    for key in CONFIGS:
        rows,se,r,x,y=load(key)
        d=len(r)
        tag='aux'+key[0]
        t=np.linalg.norm(y-x)
        eps=.005/se
        tmin,tmax=boxnorm(y-x-eps,y-x+eps)
        for i,z in enumerate(rows):
            selected.append(dict(config=key,date=z['wave_end'],aux_date=z[tag+'_end'],gap_days=z[tag+'_gap_days'],
                trusted_est=z['trusted_est'],trusted_se=se[i],aligned_aux=z[tag+'_aligned'],aux_se=z[tag+'_se'],
                ratio=r[i],rounding_halfwidth_se=eps[i],difference_se=y[i]-x[i]))
        for level in LEVELS:
            eligible=[c['method'] for c in checks if c['config']==key and int(c['level'])==level and c['decision']=='pass' and float(c['lower95'])>=level/100]
            assert set(eligible)=={'gated','trusted_buffer'}
            check,=[u for u in quad if u['config']==key and int(u['level'])==level]
            assert min(float(check[a]) for a in ['joint_bound','refined_min','compact_lower'])>=level/100
            P=params(key,level)
            for name in eligible:
                gated=name=='gated'
                inner=gated and t*t<=P['G']
                rad=np.sqrt(P['k'] if inner else P['c2'])
                weight=(P['w'] if inner else min(1.,P['a']/t**2)) if gated else 0.
                centre=x+weight*(y-x)
                branches=[]
                if gated and tmin*tmin<=P['G']:
                    branches.append((P['w'],P['w'],np.sqrt(P['k'])))
                if gated and tmax*tmax>P['G']:
                    branches.append((P['a']/tmax**2,P['a']/max(P['G'],tmin**2),np.sqrt(P['c2'])))
                if not gated:branches.append((0.,0.,rad))
                # Coordinate-wise enclosing box over every possible unrounded input.
                boxes=[]
                for w0,w1,branch_r in branches:
                    bounds=np.stack([(1-u)*(x+sgn*eps)+u*y for u in [w0,w1] for sgn in [-1,1]])
                    boxes.append((bounds.min(0),bounds.max(0),branch_r))
                # Explicit witnesses at the reported value and at corners of its rounding box.
                raw=np.vstack([x,x+eps*np.array(list(product([-1,1],repeat=d)))])
                dist2=np.sum((y-raw)**2,axis=1)
                ww=np.where(dist2<=P['G'],P['w'],P['a']/np.maximum(dist2,P['a']))[:,None] if gated else 0.
                trial_r=np.sqrt(np.where(dist2<=P['G'],P['k'],P['c2'])) if gated else rad
                alternatives=raw+ww*(y-raw)
                info=dict(config=key,level=level,method=name,d=d,discrepancy_se=t,discrepancy_min=tmin,discrepancy_max=tmax,
                    gate_radius=np.sqrt(P['G']) if gated else '',branch=('inner' if inner else 'outer') if gated else 'trusted',
                    aux_weight=weight,radius_se=rad,radius_ratio_exact=rad/np.sqrt(P['q']),
                    pp_semiaxis_min=100*rad*se.min(),pp_semiaxis_max=100*rad*se.max())
                for j,z in enumerate(rows):
                    centres.append(dict(config=key,level=level,method=name,date=z['wave_end'],aux_date=z[tag+'_end'],
                        trusted_se_pp=se[j]*100,centre_se=centre[j],centre_percent=centre[j]*se[j]*100,
                        shift_pp=(centre[j]-x[j])*se[j]*100,radius_se=rad,semiaxis_pp=rad*se[j]*100))
                for col in SCENARIOS:
                    v=np.array([float(z[col]) for z in rows])/se
                    dist=np.linalg.norm(v-centre)
                    intervals=[np.array(boxnorm(lo-v,hi-v))-br for lo,hi,br in boxes]
                    l,u=min(z[0] for z in intervals),max(z[1] for z in intervals)
                    trials=np.linalg.norm(alternatives-v,axis=1)-trial_r
                    assert l<=trials.min()+1e-10 and u>=trials.max()-1e-10
                    status=('always_in' if u<=0 else 'always_out' if l>0 else
                            'can_flip' if trials.min()<0<trials.max() else 'unresolved')
                    if gated and status=='unresolved':
                        l,u=refine(x-eps,x+eps,y,v,P)
                        status='always_in' if u<=0 else 'always_out' if l>0 else 'unresolved'
                    comparison.append(dict(config=key,level=level,method=name,scenario=col,distance_se=dist,
                        radius_se=rad,margin_se=rad-dist,inside=int(dist<=rad),rounding=status,
                        box_min_excess_se=l,box_max_excess_se=u,witness_min_excess_se=trials.min(),witness_max_excess_se=trials.max()))
                    info['in_'+col]=int(dist<=rad)
                output.append(info)
                print(info)
    write('waves.csv',selected)
    write('real_balls.csv',output)
    write('real_centres.csv',centres)
    write('real_scenarios.csv',comparison)
if __name__=='__main__':run()

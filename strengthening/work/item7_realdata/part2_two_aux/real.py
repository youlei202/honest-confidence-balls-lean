"""Observed vectors. Requires completed simulation gate. Benchmarks are comparisons only."""
from experiment import *
from itertools import product
SENS_SEED=2026121004
NSENS=20000

def labels(rule,m):
    if rule==SCREEN or (rule==HYB and not m['take_hull'][0]):
        a,b=m['keep_A'][0],m['keep_B'][0]
        return ('screen' if a or b else 'screen fallback',
                'AB' if a and b else 'A' if a else 'B' if b else 'none',
                'none' if a and b else 'B' if a else 'A' if b else 'AB')
    if rule in [HYB,HULL]: return ('half-budget hull' if rule==HYB else 'hull','AB','none')
    if rule in [RA,RB]: return ('assumed valid',rule[-1],'not tested')
    return ('dimension guard' if rule==CONTACT else 'trusted only','unused','not tested')
def sensitivity(c,z,valid,kind):
    balls,md=evaluate(c,z,False)
    out=[]
    for name in valid:
        r2,mu=balls[name]
        sel=(np.ones(len(z),bool) if name==HULL else md['take_hull'] if name==HYB else np.zeros(len(z),bool))
        keepA=sel|md['keep_A']
        keepB=sel|md['keep_B']
        R=np.sqrt(r2)
        rr=dict(d=c.d,rule=name,change=kind,n=len(z),r_min=R.min(),r05=np.quantile(R,.05),
                r50=np.median(R),r95=np.quantile(R,.95),r_max=R.max(),
                fraction_smaller=np.mean(r2<c.tr2),fraction_hull=np.mean(sel) if name==HYB else '',
                fraction_kept_A=np.mean(keepA) if name in (HYB,SCREEN,HULL) else '',
                fraction_kept_B=np.mean(keepB) if name in (HYB,SCREEN,HULL) else '')
        for j,key in enumerate(SCEN_IDS):
            rr['fraction_inside_'+key]=np.mean(norm2(mu-c.bench[j])<=r2)
        out.append(rr)
    return out
def main():
    summary,centres,scenarios,sens,match,details=[],[],[],[],[],[]
    scores=[]
    chosen_dates=[r['wave_end'] for r in chosen()]
    for r in rows():
        keep=r['wave_end'] in chosen_dates
        match.append(dict(wave_end=r['wave_end'],B_end=r['auxB_end'],B_gap_days=r['auxB_gap_days'],
                          kept=keep,through_March_8=keep and r['wave_end']<='2021-03-08'))
    write('wave_selection.csv',match)
    for d in DIMS:
        c=Config(d)
        valid=eligible(d)
        assert TR in valid
        print('d',d,'passed primary rules',valid,'augmentation seed',REAL_SEED)
        z=c.real()
        balls,m=evaluate(c,z,False)
        for j,label in enumerate('AB'):
            dj=z[0,:,j+1]-z[0,:,0]
            dk=z[0,:,2-j]-z[0,:,0]
            v=1+c.mx[j]**2
            w=dk-dj/v
            crit=ref.cutoffs(d,.1*ALPHA,'screen')[0]
            score=-dj@w/(math.sqrt(v)*np.linalg.norm(w))
            assert (score<=crit)==m['keep_'+label][0]
            scores.append(dict(d=d,label=label,screen_statistic=score,upper_cutoff=crit,
                               kept=score<=crit,pair_center_distance=np.linalg.norm(balls[RA][1]-balls[RB][1])))
        for j,date in enumerate(c.dates):
            details.append(dict(d=d,wave_end=date,trusted_se=c.se[j],rA=c.ratios[j,0],rB=c.ratios[j,1],
                 extra_sd_A=c.extra[j,0],extra_sd_B=c.extra[j,1],added_A=z[0,j,1]-c.raw[j,1],
                 added_B=z[0,j,2]-c.raw[j,2],observed_direction_A=c.dirs['observed'][j,0],
                 observed_direction_B=c.dirs['observed'][j,1],max_rounding_SE=.005/c.se[j]))
        for name in valid:
            r2,mu=balls[name]
            R=math.sqrt(r2[0])
            C=mu[0]
            branch,kept,rejected=labels(name,m)
            if name==CONTACT:
                lean,md=two_auxiliary_contact_ball(z[0],c.gamma,1,math.log(1/ALPHA),return_metadata=True)
                assert md==dict(passed=[],candidate='trusted')
                np.testing.assert_array_equal(C,lean.center)
                assert R==lean.radius
            base=dict(d=d,rule=name)
            result=base|dict(radius=R,ratio_to_trusted=R/math.sqrt(c.tr2),branch=branch,kept=kept,rejected=rejected)
            for j,date in enumerate(c.dates):
                centres.append(base|dict(wave_end=date,centre_SE=C[j],centre_uptake=C[j]*c.se[j],
                            centre_pct=100*C[j]*c.se[j],offset_from_trusted_SE=C[j]-c.raw[j,0]))
            for k,key in enumerate(SCEN_IDS):
                dist=np.linalg.norm(C-c.bench[k])
                result['inside_'+key]=bool(dist<=R)
                lo=hi=''
                if name in (TR,CONTACT):
                    abs_diff=abs(C-c.bench[k])
                    lo=np.linalg.norm(np.maximum(abs_diff-.005/c.se,0.))
                    hi=np.linalg.norm(abs_diff+.005/c.se)
                scenarios.append(base|dict(scenario=SCENARIOS[k],scenario_id=key,distance=dist,
                    radius=R,distance_over_radius=dist/R,inside=bool(dist<=R),
                    trusted_rounding_min_distance=lo,trusted_rounding_max_distance=hi))
            summary.append(result)
            print(result)
        jitter=np.broadcast_to(c.raw,(NSENS,d,3)).copy()
        jitter[:,:,1:]+=np.random.default_rng(SENS_SEED).standard_normal((NSENS,d,2))*c.extra
        sens+=sensitivity(c,jitter,valid,'augmentation_redraw')
        corners=np.array(list(product([-.005,.005],repeat=d)))
        zz=np.repeat(z,len(corners),axis=0)
        zz[:,:,0]+=corners/c.se
        sens+=sensitivity(c,zz,valid,'rounding_corners')
    write('configuration.csv',details)
    write('real_screen.csv',scores)
    write('real_balls.csv',summary)
    write('real_centres.csv',centres)
    write('real_scenarios.csv',scenarios)
    write('real_sensitivity.csv',sens)
    print('sensitivity',NSENS,'augmentation redraws, seed',SENS_SEED,'plus 2^d rounding corners, fixed SE')
if __name__=='__main__': main()

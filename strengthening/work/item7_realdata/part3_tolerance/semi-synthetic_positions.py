"""Semi-synthetic benchmark-as-truth markers. No fitting or scoring of balls."""
from optimize_rules import *
from verify import direct
from datetime import date
SC=[('-10%','bench_scen_-0.10'),('-5%','bench_scen_-0.05'),('0%','bench'),
    ('+5%','bench_scen_+0.05'),('+10%','bench_scen_+0.10')]
def positions():
    details=[];totals=[];config=[]
    print('semi-synthetic benchmark-as-truth positions',HASH)
    for tag in 'BA':
        q=Quad(tag,rs=36,ts=48);key='aux'+tag;dataset=selected(tag)
        for a,ratio in zip(dataset,q.ratios):
            dt=date.fromisoformat(a['wave_end'])
            assert (date.fromisoformat(a[key+'_end'])-dt).days==int(a[key+'_gap_days'])
            assert abs(float(a[key+'_aligned'])-float(a[key+'_est'])+float(a[key+'_bench_own_date'])-float(a['bench']))<2e-14
            config.append(dict(aux=tag,d=q.d,wave_end=a['wave_end'],aux_end=a[key+'_end'],gap_days=a[key+'_gap_days'],
                trusted_se=a['trusted_se'],aux_se=a[key+'_se'],se_ratio=ratio,jitter_sd=np.sqrt(q.q**2-ratio**2),
                through_Mar08=int(a['wave_end']<='2021-03-08')))
        grid=read('curve_'+tag+'.csv')
        # Evaluate the full-dimensional illustration at each marker abscissa.
        # This does not choose a rule for the data or report an observed ball.
        for window in ('all','through_Mar08'):
            subs=[a for a in dataset if window=='all' or a['wave_end']<='2021-03-08']
            n=len(subs)
            assert n==(q.d if window=='all' else {'A':7,'B':4}[tag])
            for scen,col in SC:
                coords=[];ratios=[]
                for a in subs:
                    x=float(a[key+'_aligned']);b=float(a[col]);se=float(a['trusted_se'])
                    delta=(x-b)/se;coords.append(delta);ratios.append(float(a[key+'_se'])/se)
                    details.append(dict(analysis='semi-synthetic',aux=tag,window=window,scenario=scen,
                                        wave_end=a['wave_end'],aux_end=a[key+'_end'],aligned=x,benchmark=b,
                                        trusted_se=se,coordinate=delta,squared=delta**2))
                # Conditional on this fixed truth and the supplied SEs. Triangle inequality
                # plus ||diag(q_i)Z|| <= max(q_i)||Z||. No jitter used for markers.
                length=math.sqrt(math.fsum(v*v for v in coords))
                err=max(ratios)*np.sqrt(stats.chi2.ppf(.95,n))
                start=min(grid,key=lambda row:abs(float(row['epsilon'])-length))
                guess=np.array([float(start[k]) for k in ('weight','gate_length','r_inner','H_trough_s')])
                w,G,r,s=walk(q,length,guess,order=FINE)
                J=direct(q,length,w,G,r,which=1)[0]
                H=direct(q,s,w,G,r).sum()
                assert min(J,H)>TARGET-1.e-7
                totals.append(dict(analysis='semi-synthetic',aux=tag,window=window,scenario=scen,
                    d_curve=q.d,n_coords=n,first_date=subs[0]['wave_end'],last_date=subs[-1]['wave_end'],
                    bias_length=length,conditional_error_95=err,conditional_low=max(0.,length-err),
                    conditional_high=length+err,full_dimension_ratio_at_marker=r/q.tr,
                    check_J=J,check_H_trough=H))
                print(tag,window,scen,n,length,err,r/q.tr)
    save('wave_configuration.csv',config)
    save('semi-synthetic_coordinates.csv',details)
    save('semi-synthetic_positions.csv',totals)
if __name__=='__main__':positions()


"""Semi-synthetic benchmark-as-truth panel. All errors are in trusted-SE units."""
from experiment import *
SYN_SEED=2026121005
M=100000
LAMBDAS=sorted(set([k/20 for k in range(21)]+[k/100 for k in range(1,11)]+[.125,.175,.225,.275]),reverse=True)
def main():
    results,inputs=[],[]
    print('Semi-synthetic, seed',SYN_SEED,'replications',M,'lambda grid',LAMBDAS)
    for d in DIMS:
        c=Config(d)
        valid=eligible(d)
        assert TR in valid
        # Mean errors about the central benchmark, using the original aligned estimates,
        # before adding fresh sampling error and independent equalisation noise.
        b=c.raw[:,1:]-c.bench[2,:,None]
        print('semi-synthetic d',d,'bias norms',np.linalg.norm(b,axis=0),'separation',np.linalg.norm(b[:,0]-b[:,1]))
        for j,date in enumerate(c.dates):
            inputs.append(dict(panel='semi-synthetic',d=d,wave_end=date,truth=c.bench[2,j]*c.se[j],
                         A_bias_SE=b[j,0],B_bias_SE_at_lambda1=b[j,1]))
        z0=c.noise(np.random.default_rng([SYN_SEED,d]),M)
        for lam in LAMBDAS:
            z=z0.copy()
            z[:,:,1:]+=b*np.array([1.,lam])
            balls,md=evaluate(c,z,False)
            for name in valid:
                r2,mu=balls[name]
                cover=norm2(mu)<=r2
                smaller=r2<c.tr2
                ratio=np.sqrt(r2/c.tr2)
                cover_k=int(cover.sum())
                small_k=int(smaller.sum())
                lo,hi,_=cp(cover_k,M)
                slo,shi,_=cp(small_k,M)
                valid_model=bool(name in (TR,CONTACT) or (lam==0 and name!=RA))
                # The manuscript's actual fallback uses T only, but the label promise is still violated for lambda>0.
                result=dict(panel='semi-synthetic',d=d,rule=name,lambda_B=lam,reps=M,
                           label_promise=lam==0,applicable_as_implemented=valid_model,
                           norm_A=np.linalg.norm(b[:,0]),norm_B=lam*np.linalg.norm(b[:,1]),
                           covered=cover_k,coverage=cover_k/M,coverage_lo95=lo,coverage_hi95=hi,
                           smaller=small_k,p_smaller=small_k/M,smaller_lo95=slo,smaller_hi95=shi,
                           p_smaller_and_covered=np.mean(smaller&cover),
                           mean_ratio=ratio.mean(),mean_ratio_mcse=ratio.std(ddof=1)/np.sqrt(M),
                           **{f'ratio_p{q:02}':v for q,v in zip((5,25,50,75,95,99),np.percentile(ratio,[5,25,50,75,95,99]))},
                           p_choose_hull=np.mean(md['take_hull']) if name==HYB else '',
                           p_screen_A_only=np.mean(md['keep_A']&~md['keep_B']) if name==SCREEN else '',
                           p_screen_B_only=np.mean(md['keep_B']&~md['keep_A']) if name==SCREEN else '',
                           p_screen_both=np.mean(md['keep_A']&md['keep_B']) if name==SCREEN else '',
                           p_screen_neither=np.mean(~md['keep_A']&~md['keep_B']) if name==SCREEN else '')
                results.append(result)
                if name in (HYB,HULL,SCREEN) and lam in (1.,.5,.1,.05,.02,0.):
                    print('semi-synthetic',d,lam,name,'coverage, smaller, median, p95',result['coverage'],
                          result['p_smaller'],result['ratio_p50'],result['ratio_p95'])
    write('semi_synthetic_biases.csv',inputs)
    write('semi_synthetic_panel.csv',results)
    print('complete',len(results),'semi-synthetic rows')
if __name__=='__main__': main()

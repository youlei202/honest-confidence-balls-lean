"""Prospective Gaussian screen. Writes no observed-data ball."""
from rules import *
from concurrent.futures import ProcessPoolExecutor
import multiprocessing
SEED=237310
N=300000
GRID=[0,.1,.25,.5,.75,1,1.5,2,2.5,3,3.5,3.75,4,4.25,4.5,4.75,5,5.25,5.5,5.75,6,6.5,7,8,9,10,11,12,14,16,20,24]
DIR=['coordinate_1','equal','observed_Y_minus_X']
def limits(c,n):
    if c==0:return 0.,0.
    return tuple(stats.beta.ppf([.025,.05],c,n-c+1))
def screen(key):
    cfg=Design(key)
    i=CONFIGS.index(key)
    d=cfg.d
    dirs=[np.eye(d)[0],np.ones(d)/np.sqrt(d),(cfg.y-cfg.x)/np.linalg.norm(cfg.y-cfg.x)]
    rows=[]
    for j,vec in enumerate(dirs):
        for b,s in enumerate(GRID):
            rng=np.random.default_rng([SEED,i,j,b])
            counts={(l,m):[0,0,0] for l in LEVELS for m in METHODS}
            for _ in range(N//50000):
                x=rng.standard_normal((50000,d))
                y=rng.standard_normal(x.shape)*cfg.r+s*vec
                z=rng.standard_normal(x.shape)
                for level,method,err2,r2 in cfg.batch(x,y,z):
                    rec=counts[level,method]
                    covered=err2<=r2
                    rec[0]+=np.count_nonzero(covered)
                    if method=='gated':
                        small=r2<cfg.par[level]['q']
                        rec[1]+=np.count_nonzero(small)
                        rec[2]+=np.count_nonzero(small&covered)
            for (level,method),(c,g,jc) in counts.items():
                low,one=limits(c,N)
                gated=method=='gated'
                rows.append(dict(config=key,level=level,d=d,method=method,direction=DIR[j],length=s,draws=N,
                        covered=c,coverage=c/N,lower95=low,one_sided95=one,gate_count=g if gated else '',
                        joint_count=jc if gated else '',joint=jc/N if gated else '',
                        joint_lower95=limits(jc,N)[0] if gated else ''))
        print('completed',key,DIR[j],len(GRID),'cells x',N,flush=True)
    return rows
if __name__=='__main__':
    assert N%50000==0 and N>=200000
    print('seed',SEED,'nice',os.nice(0),'input',SHA,flush=True)
    with ProcessPoolExecutor(4,mp_context=multiprocessing.get_context('fork')) as ex:
        rows=[row for group in ex.map(screen,CONFIGS) for row in group]
    write('screen_cells.csv',rows)
    summary=[]
    for level in LEVELS:
        for key in CONFIGS:
            for method in METHODS:
                group=[r for r in rows if r['config']==key and r['level']==level and r['method']==method]
                assert len(group)==len(GRID)*len(DIR)
                m=min(group,key=lambda r:r['lower95'])
                passed=m['lower95']>=level/100
                null=[r for r in group if r['length']==0]
                s=dict(config=key,level=level,method=method,cells=len(group),draws_per_cell=N,
                       worst_direction=m['direction'],worst_length=m['length'],min_coverage=m['coverage'],lower95=m['lower95'],
                       one_sided95=m['one_sided95'],decision='pass' if passed else 'fail',
                       min_joint_at_zero=min(r['joint'] for r in null),min_joint_lower95_at_zero=min(r['joint_lower95'] for r in null))
                summary.append(s)
                print(s)
    write('screen_summary.csv',summary)

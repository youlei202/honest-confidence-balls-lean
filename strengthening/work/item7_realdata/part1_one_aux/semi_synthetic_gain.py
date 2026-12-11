"""Semi-synthetic only. Scenario zero acts as truth and defines the scaled bias."""
from rules import *
from concurrent.futures import ProcessPoolExecutor
import multiprocessing
SEED=237311
N=50000
LAMBDAS=sorted(set([.0025,.005,.01,.015,.02,.03,.04,.06,.07,.08,.09]+[i/40 for i in range(41)]),reverse=True)
def quant(v):
    return np.quantile(v,[.50,.95],method='inverted_cdf') if len(v) else ('','')
def run(key):
    cfg=Design(key)
    i=CONFIGS.index(key)
    truth=np.array([float(z['bench']) for z in cfg.rows])/cfg.se
    bias=cfg.y-truth
    norm=np.linalg.norm(bias)
    print('semi-synthetic',key,'plug-in length',norm,flush=True)
    rows=[]
    for j,lam in enumerate(LAMBDAS):
        rng=np.random.default_rng([SEED,i,j])
        x=rng.standard_normal((N,cfg.d))
        y=rng.standard_normal(x.shape)*cfg.r+lam*bias
        z=rng.standard_normal(x.shape)
        for level,method,err2,r2 in cfg.batch(x,y,z):
            cover=err2<=r2
            nc=int(cover.sum())
            P=cfg.par[level]
            radii=np.broadcast_to(r2,cover.shape)
            small=radii<P['q']
            small_buffer=radii<P['c2']
            med,q95=quant(np.sqrt(radii/P['q']))
            cmed,c95=quant(np.sqrt(radii[cover]/P['q']))
            bmed,b95=quant(np.sqrt(radii[cover]/P['c2']))
            rows.append(dict(experiment='semi-synthetic',config=key,d=cfg.d,level=level,method=method,
                    lambda_factor=lam,real_bias_marker=int(lam==1),plugin_norm=norm,bias_length=lam*norm,
                    draws=N,covered=nc,coverage=nc/N,coverage_mcse=np.sqrt(nc/N*(1-nc/N)/N),
                    smaller=int(small.sum()),p_smaller=small.mean(),p_smaller_and_covered=(small&cover).mean(),
                    ratio_median=med,ratio_p95=q95,covered_ratio_median=cmed,covered_ratio_p95=c95,
                    p_smaller_buffer=small_buffer.mean(),covered_buffer_ratio_median=bmed,covered_buffer_ratio_p95=b95))
    print('semi-synthetic completed',key,len(LAMBDAS),'x',N,flush=True)
    return rows
if __name__=='__main__':
    print('semi-synthetic seed',SEED,'nice',os.nice(0),'input',SHA,flush=True)
    with ProcessPoolExecutor(4,mp_context=multiprocessing.get_context('fork')) as ex:
        rows=[r for group in ex.map(run,CONFIGS) for r in group]
    write('semi_synthetic_gain.csv',rows)
    write('semi_synthetic_landmarks.csv',[r for r in rows if r['lambda_factor'] in [0,.1,.25,.5,1.]])

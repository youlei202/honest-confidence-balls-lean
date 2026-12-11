"""Additional independent draws to check the selected numerical integrations. No parameter search here."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import *
from draw import locked
N=2000000
B=25000
SEED=238403
def check(j,s,t):
    p=calibration(s,t)
    d=DIMS[s]
    ratio=np.array([float(r[f'r{t}']) for r in read('coordinates.csv') if r['source']==s])
    rng=np.random.default_rng([SEED,j])
    counts=np.zeros(3,dtype=int)
    sq=lambda x: np.einsum('ij,ij->i',x,x)
    for i in range(N//B):
        x=rng.normal(size=(B,d))
        y=rng.normal(size=x.shape)*ratio
        d2=sq(y-x)
        counts[0]+=np.count_nonzero(d2<=p.G)
        counts[1]+=np.count_nonzero((d2<=p.G)&(sq((1-p.w)*x+p.w*y)<=p.k))
        # Independent trusted observations at the fixed conditional minimum.
        x=rng.normal(size=(B,d))
        y=np.zeros_like(x)
        y[:,0]=p.at_s
        d2=sq(y-x)
        inner=d2<=p.G
        w=np.where(inner,p.w,np.minimum(1.,p.a/d2))[:,None]
        centre=(1-w)*x+w*y
        counts[2]+=np.count_nonzero(sq(centre)<=np.where(inner,p.k,p.q))
    rows=[]
    for k,name,ref in zip(counts,['gate_at_zero','joint_at_zero','conditional_at_refined_s'],[p.gate0,p.joint0,p.compact_min]):
        hit=k/N
        se=np.sqrt(hit*(1-hit)/N)
        z=(hit-ref)/se
        rows.append(dict(source=s,mult=t,d=d,check=name,s=p.at_s if 'refined' in name else '',draws=N,hits=k,estimate=hit,mcse=se,quadrature=ref,z=z,flag3=int(hit+3*se<.95)))
        print(s,t,name,k,'/',N,'estimate',hit,'se',se,'z',z,flush=True)
    return rows
if __name__=='__main__':
    locked()
    print('Designs in frozen order. Seed',SEED,'nice',os.nice(0))
    rows=[z for j,(s,t) in enumerate(DESIGNS) for z in check(j,s,t)]
    write('calibration_mc.csv',rows)
    print('maximum absolute z',max(abs(z['z']) for z in rows))

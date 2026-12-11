"""Draw with replacement from fixed frames, using independent trusted and proxy streams."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import *
import multiprocessing,ctypes as ct,time
from concurrent.futures import ProcessPoolExecutor
SEED=238401
R=100000
BLOCK=5000
CUTS=NS+[20*n for n in NS]
TEMP=ROOT/'.sufficient'
def locked():
    for ln in (ROOT/'locked_design.sha256').read_text().splitlines():
        digest,name=ln.split()
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
def digest_arrays(arrays):
    h=hashlib.sha256()
    for v in arrays:h.update(v.tobytes())
    return h.hexdigest()
def make(job):
    dataset,j=job
    u=FRAME[SOURCES[dataset]]
    D=u.d
    assert D in (12,20)
    trusted=np.random.default_rng([SEED,dataset,j,0])
    auxiliary=np.random.default_rng([SEED,dataset,j,1])
    def part(rng,cuts,v):
        cuts=np.array(cuts,dtype='i4')
        width=int(cuts[-1])
        out=np.empty((BLOCK,len(cuts),2,D))
        for start in range(0,BLOCK,64):
            k=min(BLOCK-start,64)
            ix=rng.integers(0,u.N,size=(k,width),dtype=np.int32)
            LIB.accumulate(k,width,D,ix.ctypes.data,u.g.ctypes.data,v.ctypes.data,
                           len(cuts),cuts.ctypes.data,out[start:].ctypes.data)
            if start==0:
                for m,stop in enumerate(cuts):
                    ids=ix[0,:stop]
                    for power in [1,2]:
                        w=v[ids] if power==1 else v[ids]*v[ids]
                        check=np.bincount(u.g[ids],weights=w,minlength=D)
                        np.testing.assert_allclose(check,out[0,m,power-1],atol=1e-9,rtol=1e-13)
        return out
    tr=part(trusted,NS,u.U)
    ax=part(auxiliary,CUTS,u.A)
    data={'trusted':tr,'aux':ax}
    dest=TEMP/f'd{dataset}_{j}.npz'
    sig=digest_arrays(data.values())
    if REPLAY:
        assert sig==REF[dataset,j]
    else:
        np.savez(dest,**data)
    return dict(dataset=dataset,block=j,reps=BLOCK,digest=sig)
if __name__=='__main__':
    locked()
    TEMP.mkdir(exist_ok=True)
    REPLAY='--replay' in sys.argv
    if REPLAY:REF={(int(z['dataset']),int(z['block'])):z['digest'] for z in read('draw_hashes.csv')}
    FRAME={k:geometry(v) for k,v in sources().items()}
    LIB=ct.CDLL(str(ROOT/'accumulate.so'))
    LIB.accumulate.argtypes=[ct.c_int]*3+[ct.c_void_p]*3+[ct.c_int]+[ct.c_void_p]*2
    LIB.accumulate.restype=None
    print('seed',SEED,'nice',os.nice(0),'R',R,'block',BLOCK,'replay',REPLAY,flush=True)
    t=time.monotonic()
    with ProcessPoolExecutor(4,mp_context=multiprocessing.get_context('fork')) as pool:
        jobs=[(d,j) for j in range(R//BLOCK) for d in (0,1)]
        rows=[]
        for z in pool.map(make,jobs):
            print(z,'elapsed',round(time.monotonic()-t,2),flush=True)
            rows.append(z)
    if not REPLAY:write('draw_hashes.csv',rows)
    print('PASS',len(rows),'blocks',flush=True)

"""Run checkpointed simulations and reduce each completed grid point."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
import hashlib
import json
from pathlib import Path
import os

# Each worker solves small problems; additional BLAS threads oversubscribe cores.
for name in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[name]='1'

import numpy as np
from design import configurations,key,ROOT
from stats_mc import binomial,summarize
from studies import revealed_label_baselines,simulate
from theory import comparisons

PARTS=('1A','1B','2A','2B','2C','3A','3B','4','4S')
BATCH=100


def write_json(path,o):
    temp=path.with_suffix('.tmp')
    temp.write_text(json.dumps(o,indent=2,sort_keys=True,allow_nan=False)+'\n')
    temp.replace(path)


def source_digest():
    digest=hashlib.sha256()
    for path in sorted([*(ROOT/'code').glob('*.py'),
                        *(ROOT/name for name in ('design.py','studies.py','stats_mc.py','theory.py',
                                                'run_all_simulations.py','requirements.txt'))]):
        digest.update(path.name.encode())
        digest.update(path.read_bytes())
    return digest.hexdigest()


def run_batch(task):
    cfg,seed,chunk,path=task
    start=chunk*BATCH
    rv=simulate(cfg,seed,chunk,start,min(BATCH,cfg['M']-start))
    temp=path.with_suffix('.tmp')
    with temp.open('wb') as f:
        np.savez(f,**rv)
    temp.replace(path)
    return cfg,chunk



def add_revealed_label_baselines(cfg,methods,signature,target,unit):
    if not cfg['part'].startswith('2'):
        return
    methods['revealed_face_only']=methods.pop('revealed')
    data=revealed_label_baselines(cfg,signature['seed'],signature['batch'])
    for name,value in data.items():
        methods[name]=summarize(*value,cfg['n'],cfg['L'],cfg['d'],target,unit)

def reduce(cfg,out,signature):
    total=(cfg['M']+BATCH-1)//BATCH
    directory=out/'batches'/key(cfg)
    arrays={}
    for chunk in range(total):
        with np.load(directory/f'{chunk:04}.npz') as jar:
            for name in jar.files:
                arrays.setdefault(name,[]).append(jar[name])
    data={name:np.concatenate(values,axis=-1) for name,values in arrays.items()}
    for a in data.values():
        if a.shape[-1]!=cfg['M']:
            raise ValueError(f'wrong replicate count for {cfg}')
    theory,target,unit=comparisons(cfg)
    results={}
    for name,value in data.items():
        if name.startswith('flag_'):
            results[name]=binomial(np.count_nonzero(value),cfg['M'])
        else:
            results[name]=summarize(*value,cfg['n'],cfg['L'],cfg['d'],target,unit)
    add_revealed_label_baselines(cfg,results,signature,target,unit)
    write_json(out/f"{cfg['part']}-{key(cfg)}.json",
               dict(config=cfg,signature=signature,theory=theory,methods=results))
    for path in directory.glob('*.npz'):
        path.unlink()
    directory.rmdir()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fast',action='store_true')
    parser.add_argument('--parts',nargs='+',choices=PARTS,default=list(PARTS))
    parser.add_argument('--workers',type=int,default=min(24,os.cpu_count() or 1))
    parser.add_argument('--interleave',action='store_true',
                        help='finish points from each selected part in rotation')
    parser.add_argument('--seed',type=int,default=624008)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    if args.workers<1 or args.seed<0:
        parser.error('workers must be positive and seed nonnegative')
    out=(args.output or ROOT/'results'/('fast' if args.fast else 'full')).resolve()
    out.mkdir(parents=True,exist_ok=True)
    signature=dict(seed=args.seed,source_sha256=source_digest(),fast=args.fast,batch=BATCH)
    manifest=out/'manifest.json'
    if manifest.exists() and json.loads(manifest.read_text())!=signature:
        parser.error('output has a different seed or code revision; use another --output')
    write_json(manifest,signature)
    grid=sorted([c for c in configurations(args.fast) if c['part'] in args.parts],
                key=lambda c:args.parts.index(c['part']))
    if args.interleave:
        from itertools import zip_longest
        groups=[[c for c in grid if c['part']==p] for p in dict.fromkeys(args.parts)]
        # Vary bias, n, and dimension early without changing random streams.
        for group in groups:
            group.sort(key=key)
        grid=[c for row in zip_longest(*groups) for c in row if c is not None]
    remain={}
    def tasks():
        for cfg in grid:
            part=cfg['part']
            code=key(cfg)
            if (out/f'{part}-{code}.json').is_file():
                continue
            directory=out/'batches'/code
            directory.mkdir(parents=True,exist_ok=True)
            count=(cfg['M']+BATCH-1)//BATCH
            remain[code]=count-sum((directory/f'{j:04}.npz').is_file() for j in range(count))
            if remain[code]==0:
                reduce(cfg,out,signature)
            else:
                for j in range(count):
                    path=directory/f'{j:04}.npz'
                    if not path.is_file():
                        yield cfg,args.seed,j,path
    print(f'{len(grid)} grid points; {args.workers} workers; {out}',flush=True)
    iterator=iter(tasks()); jobs={}
    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        def fill():
            while len(jobs)<2*args.workers:
                task=next(iterator,None)
                if task is None: return
                jobs[executor.submit(run_batch,task)]=task
        fill()
        while jobs:
            done,_=wait(jobs,return_when=FIRST_COMPLETED)
            for future in done:
                cfg,chunk= future.result()
                del jobs[future]
                code=key(cfg)
                remain[code]-=1
                if remain[code]==0:
                    reduce(cfg,out,signature)
                    print(f"{cfg['part']} {code} M={cfg['M']} complete",flush=True)
            fill()


if __name__=='__main__':
    main()

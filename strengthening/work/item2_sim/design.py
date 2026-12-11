"""Experiment grids, independent reproducible streams and shared constants."""
import hashlib
import json
from itertools import product
from math import log
from pathlib import Path
import sys
import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'code'))
from check_multisource_frontier import EXAMPLE
from single_rules import calibration, TOLERANCE_FRACTION, VAGUE_VARIANCE
from scipy.stats import chi2

GAMMA = np.array(EXAMPLE['gamma'])
LABEL_GRID = sorted(set(np.round(np.r_[np.arange(0,4.501,.15), np.arange(2.2,3.351,.05),
                                        2.73,2.53,2.91066821,3.14935337],8)))
SINGLE_GRID = np.linspace(0,5,21).tolist()


def covariance(delta):
    # Symmetric perturbations in two different directions, normalized in Frobenius norm.
    if delta == 0:
        return GAMMA
    direction = np.array([[0,1,-1],[1,0,2],[-1,2,0]],float)
    if delta > .005:
        direction = np.array([[1,-1,0],[-1,1,0],[0,0,-1]],float)
    result = GAMMA + delta*direction/np.linalg.norm(direction)
    np.linalg.cholesky(result)
    return result


def key(config):
    return hashlib.sha256(json.dumps(config,sort_keys=True,separators=(',',':')).encode()).hexdigest()[:20]


def stream(config, seed, role):
    # These settings change rules or summaries, never the generated observations.
    draw_cfg = {k:v for k,v in config.items() if k not in
                ('finite_target_radius2','tolerance_fraction','vague_variance')}
    digest=hashlib.sha256(f'{key(draw_cfg)}:{role}'.encode()).digest()
    return np.random.default_rng(np.random.SeedSequence([seed,*np.frombuffer(digest,dtype='<u4').tolist()]))


def configurations(fast):
    def row(part,M,**kwargs):
        if part == '1A':
            p = calibration(kwargs['d'], kwargs['L'])
            kwargs.update(finite_target_radius2=p['kappa'] if p['kappa'] is not None else p['c2'],
                          tolerance_fraction=TOLERANCE_FRACTION, vague_variance=VAGUE_VARIANCE)
        elif part == '2A':
            kwargs['finite_target_radius2'] = float(GAMMA[0,0]*chi2.isf(np.exp(-kwargs['L']),kwargs['d'])/2)
        return dict(part=part,M=(6 if part=='4S' else 12 if part in ('2A','2B','2C','3B','4') else 60) if fast else M,**kwargs)
    cs = [0.,2.73,3.15,4.] if fast else SINGLE_GRID
    for delta,d,c in product([.05] if fast else [.05,.01,.001],[10,25] if fast else [5,10,25,50],cs):
        yield row('1A',100000 if delta==.001 else 50000,L=-log(delta),d=d,c=c,n=1)
    for L,c in product([10,40] if fast else [10,20,40,80,160],cs):
        yield row('1B',20000,L=L,d=L,c=c,n=1)
    labels=[0.,2.73,2.9,3.15,3.8] if fast else LABEL_GRID
    for delta,d,i,c in product([.05] if fast else [.05,.01],[20] if fast else [20,40,80],[1,2],labels):
        yield row('2A',20000,L=-log(delta),d=d,c=c,n=1,label=i,perturb=0.)
    for L,i,c in product([20,80] if fast else [20,40,80,160,320],[1,2],labels):
        yield row('2B',10000,L=L,d=L,c=c,n=1,label=i,perturb=0.)
    for perturb,i,c in product([.005,.01],[1,2],labels):
        yield row('2C',10000,L=80,d=80,c=c,n=1,label=i,perturb=perturb)
    for d,delta,p,h in product([100,1000,5000] if fast else [100,300,1000,5000,20000,50000],[.05] if fast else [.05,.01],
                              [0.,2.] if fast else [0.,.5,1.,2.,4.],[-1,0,1]):
        yield row('3A',10000,L=-log(delta),d=d,p=p,h=h,n=1)
    for q,c,placement in product([1,2,3],[2.] if fast else [0.,1.,3.,8.],['aligned','alternating','orthogonal']):
        yield row('3B',5000,L=-log(.05),d=40,n=1,q=q,c=c,placement=placement)
    for d,n,law,c in product([20] if fast else [20,40],[200,2000] if fast else [200,500,2000,10000],
                           ['gaussian','laplace','student5'],[2.73,3.15] if fast else [0.,2.73,3.15,3.8]):
        yield row('4',10000,L=-log(.05),d=d,n=n,law=law,c=c,label=1)
    yield row('4S',10000,L=-log(.05),d=20,n=50000,law='gaussian',c=3.15,label=1)

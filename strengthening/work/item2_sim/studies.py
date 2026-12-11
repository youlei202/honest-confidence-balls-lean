"""One independent, checkpointable Monte Carlo batch per call."""
from copy import deepcopy
from itertools import combinations
from math import exp, log, sqrt
import numpy as np
from scipy.stats import chi2, wishart
from design import GAMMA, covariance, stream
from auxiliary_confidence_balls import (_chi_upper, two_study_ball,
    correlated_study_ball, two_auxiliary_contact_ball, original_observations_ball)
from auxiliary_confidence_balls import _many_study_calibration, _many_study_weights
from finite_sample import finish_raw, fit_pilot, pilot_sizes
from label_bias_frontier import _pair_transform

from single_rules import evaluate as one_aux_rules
from two_aux_rules import evaluate as two_aux_rules

FACES=[{0,1},{0,2}]


def single(cfg,rng,M):
    d,L,c=cfg['d'],cfg['L'],cfg['c']
    level=L+log(2)
    z=rng.normal(size=(M,d,2))
    z[:,0,1]+=c*sqrt(L)
    x=z[:,:,0]; diff=z[:,:,1]-x
    err=np.sum(x*x,axis=1)
    exact=chi2.isf(exp(-L),d)
    cap=_chi_upper(d,level)
    radius=np.full(M,cap)
    error=err.copy()
    t=np.sum(diff**2,axis=1)/level
    g=cap/level+1e-7
    a,a0=d/level,(d-1)/level
    cutoff=(level+log(2)+3*log(2*(1+level)))*(1+level)/level**2
    # At fixed diagnostic t this Gram has affine minimum g for EVERY weight.
    # A strictly feasible witness forces the certified procedure to take its cap.
    certified=np.zeros(M,dtype=bool)
    for w in np.linspace(0,.5,13):
        y=g+t*(1-w)**2
        q=g*t/y
        v=np.minimum(a,y)
        cost=(g+t*w*w-a0-a0*np.log(q/a0)+v-a-a*np.log(v/a))/2
        certified |= cost<cutoff-1e-7
    for j in np.flatnonzero(~certified):
        b=two_study_ball(x[j],z[j,:,1],1,L)
        radius[j],error[j]=b.radius**2,b.center@b.center
    out = one_aux_rules(x, diff, cfg) if cfg.get("part", "1A") == "1A" else {}
    return dict(**out, proposed=np.array([radius,error]),trusted=np.array([np.full(M,exact),err]),
                pooled_zero=np.array([np.full(M,exact/2),np.sum((x+diff/2)**2,axis=1)]),
                flag_fallback_witness=certified)


def many(cfg,rng,M):
    d,L=cfg['d'],cfg['L']
    gamma=np.eye(3)
    difference_map,contrast_cov,eps,zeta=_many_study_calibration(d,gamma,L)
    cap=_chi_upper(d,L)
    q=chi2.isf(exp(-L),d)
    if zeta>=1:
        # Preserve the small-d simulation: the guard discards both auxiliaries.
        trusted=rng.normal(size=(M,d))
        pool=(trusted+sqrt(2)*rng.normal(size=(M,d)))/3
        error=np.sum(trusted**2,axis=1)
        return dict(proposed=np.array([np.full(M,sqrt(cap)**2),error]),
                    trusted=np.array([np.full(M,q),error]),
                    oracle=np.array([np.full(M,q/3),np.sum(pool**2,axis=1)]))
    # The biases lie in the first two feature coordinates. Orthogonal
    # Gaussian coordinates contribute an independent central Wishart Gram.
    top=rng.normal(size=(M,2,3))
    rest=wishart.rvs(df=d-2,scale=gamma,size=M,random_state=rng).reshape(M,3,3)
    noise_gram=rest+top.transpose(0,2,1)@top
    strength=sqrt(d*cfg['p'])
    top[:,0,1]+=strength
    top[:,0,2]+=cfg['h']*strength
    top[:,1,2]+=sqrt(1-cfg['h']**2)*strength
    observed_gram=rest+top.transpose(0,2,1)@top
    contrast_grams=difference_map.T@observed_gram@difference_map
    radius=np.full(M,cap)
    error=noise_gram[:,0,0].copy()
    fallback=np.ones(M,dtype=bool)
    for j,cross in enumerate(contrast_grams):
        fit=_many_study_weights(cross,gamma,contrast_cov,d,1,eps,zeta)
        if fit is not None:
            weights,radius[j]=fit
            error[j]=weights@observed_gram[j]@weights
            fallback[j]=False
    return dict(proposed=np.array([radius,error]),
                trusted=np.array([np.full(M,q),noise_gram[:,0,0]]),
                oracle=np.array([np.full(M,q/3),noise_gram.sum(axis=(1,2))/9]),
                flag_trusted_fallback=fallback)


def revealed_label_baselines(cfg, seed, batch_size):
    """Replay the same Gaussian draws using only the two known unbiased studies."""
    d,L,label,M=cfg['d'],cfg['L'],cfg['label'],cfg['M']
    gamma=covariance(cfg['perturb'])
    chol=np.linalg.cholesky(gamma)
    weights,_=_pair_transform(gamma,label)
    variance=weights@gamma@weights
    error=np.empty(M)
    for i,start in enumerate(range(0,M,batch_size)):
        count=min(batch_size,M-start)
        rng=stream(cfg,seed,f'data:{i}')
        z=rng.normal(size=(count,d,3))@chol.T
        center=z@weights
        error[start:start+count]=np.sum(center**2,axis=1)
    return {
        'revealed_gls': (np.full(M,variance*chi2.isf(exp(-L),d)),error),
        'revealed_pair_matched': (np.full(M,variance*_chi_upper(d,L+log(12))),error),
    }


def store_ball(out,name,ball):
    out.setdefault(name,[]).append((ball.radius**2,float(ball.center@ball.center)))


def selected(out,name,meta,label):
    for key,value in [('correct',label in meta['passed']),('wrong',3-label in meta['passed']),
                      ('both',len(meta['passed'])==2)]:
        out.setdefault('flag_'+name+'_'+key,[]).append(value)


def normal_summary(cfg,rng):
    n,d,L=cfg['n'],cfg['d'],cfg['L']
    strict=cfg['part']=='4S'
    k,size=pilot_sizes(n,d,3,L,strict)
    used=2*k*size; N=n-used; chol=np.linalg.cholesky(GAMMA)
    # Independent Wishart group sufficient statistics of Gaussian pair differences;
    # pair sums (hence the pilot mean) are independent of all these matrices.
    blocks=wishart.rvs(df=size*d,scale=GAMMA/(size*d),size=k,random_state=rng).reshape(k,3,3)
    estimate,band=fit_pilot(blocks,strict)
    certified=None
    if strict:
        zeta=size**(-.25)
        certified=np.sum((band[:,0]>=1/(1+3*zeta)) & (band[:,-1]<=1/(1-3*zeta)))>k/2
        if not certified: estimate=np.eye(3)
    main_noise=rng.normal(size=(d,3))@chol.T
    pilot_noise=rng.normal(size=(d,3))@chol.T
    mean=main_noise/sqrt(N)
    total=(sqrt(N)*main_noise+sqrt(used)*pilot_noise)/n
    mean[0,2]+=cfg['c']*sqrt(L/n)
    total[0,2]+=cfg['c']*sqrt(L/n)
    return [(total,GAMMA,n),(mean,estimate,N)],certified


def rows(cfg,rng):
    n,d=cfg['n'],cfg['d']
    a=rng.normal(size=(n,d,3))@np.linalg.cholesky(GAMMA).T
    if cfg['law']=='laplace': scale=np.sqrt(rng.exponential(size=n))
    else: scale=np.sqrt(3/rng.chisquare(5,size=n))
    a*=scale[:,None,None]
    a[:,0,2]+=cfg['c']*sqrt(cfg['L']/n)
    return a


def simulate(cfg,seed,chunk,start,count):
    part=cfg['part']; d,L,n=cfg['d'],cfg['L'],cfg['n']
    rng=stream(cfg,seed,f'data:{chunk}')
    if part.startswith('1'): return single(cfg,rng,count)
    if part=='3A': return many(cfg,rng,count)
    out={}; label=cfg.get('label',1)
    gamma=covariance(cfg.get('perturb',0.))
    exact=chi2.isf(exp(-L),d)
    smooth=[stream(cfg,seed,f'smooth:{i}:{chunk}') for i in range(2)]
    if part == '2A':
        batch = rng.normal(size=(count,d,3)) @ np.linalg.cholesky(gamma).T
        batch[:,0,3-label] += cfg['c']*sqrt(L)
    for i in range(count):
        if part.startswith('2'):
            if part == '2A':
                z = batch[i]
            else:
                z=rng.normal(size=(d,3))@np.linalg.cholesky(gamma).T
                z[0,3-label]+=cfg['c']*sqrt(L)
            b,meta=two_auxiliary_contact_ball(z,gamma,1,L,return_metadata=True)
            store_ball(out,'proposed',b); selected(out,'proposed',meta,label)
            store_ball(out,'joint_only',correlated_study_ball(z,gamma,1,L,FACES,retain_all=True))
            store_ball(out,'revealed',correlated_study_ball(z,gamma,1,L,[{0,label}],retain_all=True))
            out.setdefault('trusted',[]).append((gamma[0,0]*exact,z[:,0]@z[:,0]))
        elif part=='3B':
            q=cfg['q']; clean=np.arange(q+1)
            z=rng.normal(size=(d,5))
            for k in range(3-q+1):
                axis=k if cfg['placement']=='orthogonal' else 0
                sign=(-1)**k if cfg['placement']=='alternating' else 1
                z[axis,q+1+k]+=sign*cfg['c']*sqrt(L)
            faces=[{0,*f} for f in combinations(range(1,5),q)]
            store_ball(out,'proposed',correlated_study_ball(z,np.eye(5),1,L,faces))
            pooled=z[:,clean].mean(axis=1)
            out.setdefault('oracle',[]).append((exact/(q+1),pooled@pooled))
            out.setdefault('trusted',[]).append((exact,z[:,0]@z[:,0]))
        else:
            strict=part=='4S'
            if cfg['law']=='gaussian':
                data,certified=normal_summary(cfg,rng)
                if strict: out.setdefault('flag_structured_band',[]).append(certified)
                if strict:
                    legacy_smooth=deepcopy(smooth[1])
                pairs=[finish_raw(mu,g,n,N,L,1.,sm,True,None,None,{},True)
                       for (mu,g,N),sm in zip(data,smooth)]
                total=data[0][0]
                if strict:
                    mu,g,N=data[1]
                    legacy,meta=finish_raw(mu,g,n,N,L,1.,legacy_smooth,True,None,None,{},True,
                                           total_row_reference=True)
                    store_ball(out,'estimated_total_ref',legacy)
                    selected(out,'estimated_total_ref',meta,label)
            else:
                a=rows(cfg,rng); total=a.mean(axis=0)
                pairs=[original_observations_ball(a,L,known_covariance=g,use_contact_test=True,
                       truncation_scale='polynomial' if cfg['law']=='student5' else None,
                       rng=sm,return_metadata=True) for g,sm in zip([GAMMA,None],smooth)]
            for name,(ball,meta) in zip(['known','estimated'],pairs):
                selected(out,name,meta,label); store_ball(out,name,ball)
            out.setdefault('trusted_gaussian_ref',[]).append((GAMMA[0,0]*exact/n,total[:,0]@total[:,0]))
            w=np.linalg.solve(GAMMA[:2,:2],np.ones(2)); w/=w.sum()
            pooled=total[:,:2]@w
            out.setdefault('oracle_gaussian_ref',[]).append((exact*(w@GAMMA[:2,:2]@w)/n,pooled@pooled))
    result = {k:np.asarray(v).T for k,v in out.items()}
    if part == '2A':
        result.update(two_aux_rules(batch, gamma, exp(-L)))
    return result

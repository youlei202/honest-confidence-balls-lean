"""Numerical paper frontiers, reported separately from Monte Carlo quantiles."""
from functools import lru_cache
from itertools import combinations
from math import log,sqrt
import numpy as np
import cvxpy as cp
from scipy.stats import ncx2
from design import covariance
from auxiliary_confidence_balls import _chi_upper
from check_all_bias_profiles import norm_profile
from check_multisource_frontier import upper_chi_root, frontier
from label_bias_frontier import contact,revealed_value,MixedProgram,_solve


def solve_benchmark(problem):
    try:
        return _solve(problem)
    except cp.error.SolverError:
        # A cold retry avoids carrying an unstable interior-point state along
        # the one-dimensional mixture search. Verify the primal residual.
        try:
            value=problem.solve(solver='CLARABEL',warm_start=False,tol_gap_rel=1e-8,
                                tol_gap_abs=1e-8,tol_feas=1e-8,max_iter=500,
                                static_regularization_constant=1e-7)
        except cp.error.SolverError:
            value=problem.solve(solver='SCS',warm_start=False,eps=1e-8,max_iters=50000)
        if problem.status not in (cp.OPTIMAL,cp.OPTIMAL_INACCURATE) or not np.isfinite(value):
            raise ArithmeticError(f'mixture benchmark retry returned {problem.status}')
        violation=max(float(np.max(c.violation())) for c in problem.constraints)
        if not np.isfinite(violation) or violation>2e-6:
            raise ArithmeticError(f'mixture benchmark retry primal violation {violation:g}')
        return float(value)


@lru_cache(maxsize=256)
def label_theory(d,L,i,c,perturb):
    gamma=covariance(perturb); v=d/L
    B,H=contact(gamma,i,v)
    pure=revealed_value(gamma,i,c*c,v)
    if c*c < B-2e-6:
        lo,hi,_=MixedProgram(gamma,i,v).maximum(c*c,.007,solve=solve_benchmark)
        return dict(value=max(pure,lo),upper=max(pure,hi),oracle=pure,contact=sqrt(B))
    return dict(value=pure,upper=pure,oracle=pure,contact=sqrt(B))


def single_envelope(d,L,c):
    # Maximize the ideal finite Gram height simultaneously over the entire
    # noncentral chi-square diagnostic event of probability 1-exp(-L).
    l=L+log(2); a=d/l; a0=(d-1)/l
    cutoff=(l+log(2)+3*log(2*(1+l)))/((l/(1+l))*l)
    tmax=2/l*ncx2.isf(np.exp(-L),d,L*c*c/2)
    if not np.isfinite(tmax) or tmax<=0:
        raise ArithmeticError('noncentral chi-square inverse survival failed')
    G=cp.Variable((2,2),symmetric=True); x,y,z=G[0,0],G[1,1],G[0,1]
    q=cp.Variable(pos=True); v=cp.Variable(pos=True); height=cp.Variable()
    cost=(x-a0-a0*cp.log(q/a0)+v-a-a*cp.log(v/a))/2
    problem=cp.Problem(cp.Maximize(height),[x+y-2*z<=tmax,v<=y,v<=a,cost<=cutoff,
                   cp.bmat([[x-q,z],[z,y]])>>0,G-height*np.ones((2,2))>>0])
    problem.solve(solver='CLARABEL')
    if problem.status not in (cp.OPTIMAL,cp.OPTIMAL_INACCURATE): raise ArithmeticError(problem.status)
    fallback=_chi_upper(d,l)/L
    return dict(t_upper=float(tmax),ideal_gram_envelope=min(fallback,float(height.value)*l/L),
                implementation_upper=fallback,calibration_overhead=(l*cutoff-L)/L)


@lru_cache(maxsize=3)
def geometry_bounds(q):
    # Exponential number of reliability catalogues reduces to one nominal face
    # by exchangeability. Keep both endpoints of the numerical outer enclosure.
    v=40/-log(.05); faces=[{0,*s} for s in combinations(range(1,5),q)]
    cutoff=sqrt(2*upper_chi_root(v,3))+1
    result=frontier(np.eye(5),v,faces,faces[0],cutoff,.12,1)
    upper=upper_chi_root(v,1)
    return dict(value=result[0],upper=min(upper,result[1]),solves=int(result[3]))


def comparisons(cfg):
    part,d,L=cfg['part'],cfg['d'],cfg['L']
    c=cfg.get('c',0.)
    v=d/L
    if part.startswith('1'):
        target=norm_profile(v,c*c)
        details={'value':target}
        if part=='1B':
            details.update(single_envelope(d,L,c))
        return details,target,'L'
    if part=='3A':
        p=cfg['p']; h=cfg['h']
        target=(1+p*(1+h))/(3+p*(1+h))
        return {'value':target},target,'d'
    if part=='3B':
        details=geometry_bounds(cfg['q'])
        return details,details['upper'],'L'
    if part=='4S' or part=='4':
        details=label_theory(d,L,1,c,0.)
        return details,details['upper'],'L'
    details=label_theory(d,L,cfg['label'],c,cfg['perturb'])
    return details,details['upper'],'L'

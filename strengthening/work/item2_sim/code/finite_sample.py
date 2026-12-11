"""Finite-sample Gaussian label selection and independent raw-data pilots."""
from functools import lru_cache
from math import ceil, log, sqrt

import cvxpy as cp
import numpy as np
from scipy.linalg import eigvalsh
from scipy.special import gammaln

from auxiliary_confidence_balls import Ball, _chi_upper, _study_data, _validate_scales, correlated_study_ball
from label_bias_frontier import DIFFERENCES, _pair_transform, contact
from label_contact_geometry import nominal_gradient, profiled_length


@lru_cache(maxsize=96)
def contact_tests(covariance_key, dimension, level):
    """The rounded competing tilt is recalibrated over every competing bias."""
    gamma = np.asarray(covariance_key)
    C = DIFFERENCES.T @ gamma @ DIFFERENCES
    precision = np.linalg.inv(C)
    chol = np.linalg.cholesky(C)
    tau = dimension / level
    tests = []
    for valid in (1, 2):
        try:
            bias, H = contact(gamma, valid, tau)
            A = nominal_gradient(H, bias, precision, valid, tau)
            other = 3-valid
            profiled = profiled_length(H, precision, other, tau)
            tilt = nominal_gradient(H, profiled, precision, other, tau)
            axis = np.linalg.solve(chol, np.eye(2)[:, valid-1])
            supporting_test = None
            for repair in (0., 1e-10, 1e-8, 1e-6, 1e-4):
                U = tilt - repair*precision
                eigen, basis = np.linalg.eigh(chol.T @ U @ chol)
                if eigen.max() >= .5:
                    continue
                tilted = eigen/(1-2*eigen)
                if ((basis.T@axis)**2) @ tilted > -1e-13:
                    continue
                shape = (dimension-1)/2
                log_factor = 0.
                if shape > 1 and np.max(abs(tilted)) > 0:
                    log_factor = min(0., (shape-1)*(log(shape-1)-1)-gammaln(shape)
                                     -log(2*np.max(abs(tilted))))
                threshold = -tau*np.log1p(-2*eigen).sum()/2 + (level+log(12)+log_factor)/level
                supporting_test = (U, threshold)
                break
            tests.append((bias, H, A, np.trace(A@H), supporting_test))
        except (ArithmeticError, cp.error.SolverError, np.linalg.LinAlgError, ValueError):
            tests.append(None)
    return tuple(tests)


def contact_ball(observations, covariance, n, log_failure, *, return_metadata=False):
    z, gamma = _study_data(observations, covariance, n, log_failure)
    d, m = z.shape
    if m != 3:
        raise ValueError("the contact model has three study columns")
    L = log_failure
    level = L+log(12)
    q = _chi_upper(d, level)
    candidates = [('trusted', Ball(z[:, 0].copy(), sqrt(gamma[0, 0]*q/n)))]
    diff = z[:, 1:] - z[:, [0]]
    with np.errstate(over='ignore',invalid='ignore'):
        H = n/L*(diff.T@diff)
    C = DIFFERENCES.T@gamma@DIFFERENCES
    fibers = np.isfinite(H).all() and np.max(abs(H)) <= max(1e6,L)*max(1.,d/L)*max(C.diagonal())
    if fibers:
        both = correlated_study_ball(z,gamma,n,level,[{0,1},{0,2}],retain_all=True)
        candidates.append(('both',both))
    passed = []
    if d >= 16:
        fits = contact_tests(tuple(map(tuple,gamma)), d, L) if fibers else (None,None)
        for valid, fit in zip((1,2),fits):
            free = 2-valid
            marginal = np.linalg.norm(diff[:,free]) > sqrt(C[free,free]*q/n)
            hyperplane = fit is not None and fit[4] is not None and np.trace(fit[4][0]@H) >= fit[4][1]
            if not (marginal or hyperplane):
                continue
            passed.append(valid)
            t, _ = _pair_transform(gamma,valid)
            candidates.append((f'pair-{valid}',Ball(z@t,sqrt((t@gamma@t)*q/n))))
            if fibers:
                candidates.append((f'face-{valid}',correlated_study_ball(
                    z,gamma,n,level,[{0,valid}],retain_all=True)))
    name, ball = min(candidates,key=lambda item:item[1].radius)
    meta = {'passed':passed,'candidate':name}
    return (ball,meta) if return_metadata else ball


def pilot_sizes(n,d,m,L,strict):
    if strict:
        groups, group_size = ceil(d*m+L), ceil(L**5)
        count = 2*groups*group_size
        if count >= n:
            raise ValueError(f"S16 exponential pilot needs {count} pilot rows plus main observations")
        return groups, group_size
    pairs = max(1, min(n//4, ceil(sqrt(n*(m+L))/2)))
    groups = min(pairs, max(1,ceil(2*L)))
    return groups, max(1,pairs//groups)


def fit_pilot(blocks, strict=False):
    # Each block is a group mean of symmetrized pair-difference products.
    # Estimate diagonal entries and (e_i+e_j) quadratic forms by medians.
    m = blocks.shape[-1]
    diag = np.diagonal(blocks,axis1=1,axis2=2)
    var = np.median(diag,axis=0)
    fit = np.diag(var)
    for i in range(m):
        for j in range(i):
            plus = np.median(diag[:,i]+diag[:,j]+2*blocks[:,i,j])
            fit[i,j] = fit[j,i] = (plus-var[i]-var[j])/2
    eigen,basis = np.linalg.eigh(fit)
    floor = max(np.finfo(float).tiny, max(abs(eigen))*1e-10)
    fit = (basis*np.maximum(eigen,floor))@basis.T
    if strict:
        # A majority Loewner band certifies both inequalities for the
        # median of the structured group quadratic forms in every direction.
        good = [eigvalsh(B,fit) for B in blocks]
        return fit, np.asarray(good)
    return fit, None


def geometric_median(group_means):
    x = np.median(group_means,axis=0)
    for _ in range(150):
        distance = np.linalg.norm((group_means-x).reshape(len(group_means),-1),axis=1)
        w = 1/np.maximum(distance,1e-12)
        y = np.average(group_means,weights=w,axis=0)
        if np.linalg.norm(x-y) <= 1e-10*(1+np.linalg.norm(x)):
            return y
        x = y
    return x


def raw_ball(samples, log_failure, valid_faces=None, known_covariance=None,
             use_contact_test=False, truncation_scale=None, smoothing_sigma=None,
             *,rng=None,pilot='practical',return_metadata=False):
    data = np.asarray(samples,dtype=float)
    L = float(log_failure)
    if data.ndim == 2:
        m = len(known_covariance) if known_covariance is not None else 3
        if data.shape[1] % m:
            raise ValueError("flat rows must contain d complete study blocks")
        data = data.reshape(len(data),-1,m)
    if data.ndim != 3 or min(data.shape)<1 or len(data)<4 or not np.isfinite(data).all():
        raise ValueError("expected at least four finite iid rows of shape (d,m)")
    n,d,m = data.shape
    _validate_scales(n,L)
    if pilot not in ('practical','s16-exp'):
        raise ValueError("unknown pilot schedule")
    if pilot=='s16-exp' and truncation_scale is not None:
        raise ValueError("the strict control uses the exponential-moment schedule")
    if use_contact_test and (m!=3 or (valid_faces is not None and
            {frozenset(f) for f in valid_faces}!={frozenset((0,1)),frozenset((0,2))})):
        raise ValueError("contact selection requires the two three-study reliability faces")
    rng = np.random.default_rng(rng)
    start = 0
    metadata = {'pilot':pilot,'covariance_rows':0,'location_rows':0,'replaced':0}
    if known_covariance is None:
        groups,size = pilot_sizes(n,d,m,L,pilot=='s16-exp')
        start = 2*groups*size
        diff = (data[1:start:2]-data[:start:2]).reshape(groups,size*d,m)/sqrt(2)
        blocks = diff.transpose(0,2,1)@diff/(size*d)
        gamma,band = fit_pilot(blocks,strict=pilot=='s16-exp')
        metadata.update(covariance_rows=start,groups=groups,group_size=size)
        if band is not None:
            zeta = size**(-.25)
            in_band = (band[:,0]>=1/(1+3*zeta)) & (band[:,-1]<=1/(1-3*zeta))
            certified = np.count_nonzero(in_band)>groups/2
            metadata['pilot_band_certified'] = bool(certified)
            if not certified:
                gamma = np.eye(m)
    else:
        _,gamma = _study_data(data[0],known_covariance,n,L)
    chol = np.linalg.cholesky(gamma)
    if truncation_scale is not None:
        groups = min(ceil(2*L),max(1,(n-start)//8))
        size = max(1,min(ceil(sqrt(n)),(n-start)//(4*groups)))
        end = start+groups*size
        centers = data[start:end].reshape(groups,size,d,m).mean(axis=1)
        inv = np.linalg.inv(chol.T)
        a = geometric_median(centers@inv)@chol.T
        metadata['location_rows'] = end-start
        start = end
        N = n-start
        if truncation_scale == 'polynomial':
            nu = 2.5
            lower = sqrt(d*m)*(N/L)**(1/(2*(1+nu)))
            R = sqrt(lower*sqrt(N/L))
        else:
            R = float(truncation_scale)
        if not np.isfinite(R) or R<=0:
            raise ValueError("truncation radius must be finite and positive")
        deviations = data[start:]-a
        length = np.linalg.norm((deviations@inv).reshape(N,-1),axis=1)
        keep = length<=R
        mean = a+deviations[keep].sum(axis=0)/N
        metadata.update(replaced=int((~keep).sum()),truncation_radius=R)
    else:
        N = n-start
        mean = data[start:].mean(axis=0)
        R = 1.
    return finish_raw(mean,gamma,n,N,L,R,rng,use_contact_test,valid_faces,
                      smoothing_sigma,metadata,return_metadata)


def finish_raw(mean,gamma,n,N,L,R,rng,use_contact_test,valid_faces,
               smoothing_sigma,metadata,return_metadata,*,total_row_reference=False):
    d,m=mean.shape
    chol=np.linalg.cholesky(gamma)
    sigma = (R*R*L/N)**.25 if smoothing_sigma is None else float(smoothing_sigma)
    if not np.isfinite(sigma) or sigma < 0:
        raise ValueError("smoothing standard deviation must be finite and nonnegative")
    mean = mean+sigma/sqrt(N)*(rng.normal(size=(d,m))@chol.T)
    # Variance of the sample mean plus independent smoothing, in units of
    # 1/N. The supplement spends a factor four of its failure budget.
    reference = gamma if total_row_reference else gamma*(1+sigma**2)
    effective_n = n if total_row_reference else N
    if use_contact_test:
        ball,selection = contact_ball(mean,reference,effective_n,L+log(4),return_metadata=True)
        metadata.update(selection)
    else:
        ball = correlated_study_ball(mean,reference,effective_n,L+log(4),valid_faces)
        metadata.update(passed=[],candidate='gaussian')
    metadata.update(main_rows=N,reference_rows=effective_n,smoothing_sigma=sigma)
    return (ball,metadata) if return_metadata else ball

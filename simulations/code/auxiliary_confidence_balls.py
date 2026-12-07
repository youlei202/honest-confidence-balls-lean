"""Finite-sample Gaussian confidence balls for a trusted study and possibly biased auxiliaries.

The functions return a center and a Euclidean radius. log_failure is log(1/delta).
The two-study optimization uses a supporting-plane upper bound for the selected
weight. Numerical evaluations use floating-point arithmetic.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import log, log1p, sqrt

import cvxpy as cp
import numpy as np
from scipy.linalg import eigvalsh
from scipy.optimize import brentq


@dataclass
class Ball:
    center: np.ndarray
    radius: float


@lru_cache(maxsize=256)
def _chi_upper(d, level):
    def equation(step):
        difference = (step - log1p(step) if step >= 1e-4
                      else step**2 * (.5 - step/3 + step**2/4 - step**3/5))
        return d * difference - 2*level

    upper = 2*sqrt(level/d) + 2*level/d + 1
    return d * (1 + brentq(equation, 0, upper, xtol=2e-15))


def _validate_scales(n, log_failure):
    if not np.isfinite(n) or n <= 0 or not np.isfinite(log_failure) or log_failure <= 0:
        raise ValueError("n and log_failure must be finite and positive")


@lru_cache(maxsize=48)
def _single_template(a, a0, cutoff):
    t = cp.Parameter(nonneg=True)
    gram = cp.Variable((2, 2), symmetric=True)
    x, y, z = gram[0, 0], gram[1, 1], gram[0, 1]
    perpendicular = cp.Variable(pos=True)
    truncated_y = cp.Variable(pos=True)
    height = cp.Variable()
    cost = ((x-a0 - a0*cp.log(perpendicular/a0))
            + (truncated_y-a - a*cp.log(truncated_y/a))) / 2
    constraints = [x+y-2*z == t, truncated_y <= y, truncated_y <= a, cost <= cutoff,
                   cp.bmat([[x-perpendicular, z], [z, y]]) >> 0,
                   gram - height*np.ones((2, 2)) >> 0]
    problem = cp.Problem(cp.Maximize(height), constraints)
    return t, gram, problem


def two_study_ball(trusted, auxiliary, n, log_failure):
    """Two independent Gaussian vectors, each with covariance I/n, unrestricted bias."""
    _validate_scales(n, log_failure)
    first, second = np.asarray(trusted, dtype=float), np.asarray(auxiliary, dtype=float)
    if first.ndim != 1 or first.size == 0 or second.shape != first.shape:
        raise ValueError("expected two vectors of the same positive dimension")
    if not np.all(np.isfinite(first)) or not np.all(np.isfinite(second)):
        raise ValueError("observations must be finite")
    d = first.size
    level = log_failure + log(2)
    fallback = Ball(first.copy(), sqrt(_chi_upper(d, level)/n))
    if d == 1:
        return fallback
    with np.errstate(over="ignore", invalid="ignore"):
        difference = second - first
        t = float(difference @ difference) * (n/level)
    if not np.isfinite(t) or t == 0:
        return fallback
    a, a0 = d/level, (d-1)/level
    tilt = level/(1+level)
    cutoff = (level + log(2) + 3*log(2*(1+level))) / (tilt*level)

    parameter, gram, problem = _single_template(a, a0, cutoff)
    parameter.value = t
    try:
        problem.solve(solver="CLARABEL", warm_start=False, tol_gap_rel=1e-9, tol_gap_abs=1e-9,
                      tol_feas=1e-9, max_iter=500)
    except cp.error.SolverError:
        return fallback
    if gram.value is None or problem.status not in {cp.OPTIMAL, cp.OPTIMAL_INACCURATE}:
        return fallback

    x, y, z = gram.value[0, 0], gram.value[1, 1], gram.value[0, 1]
    if y <= 0 or not np.isfinite(y):
        return fallback
    q = x-z*(z/y)
    if q <= 0 or not np.isfinite(q):
        return fallback
    weight = (x-z)/t
    loss = np.array([(1-weight)**2, weight**2, 2*weight*(1-weight)])
    local_cost = (x-a0-a0*log(q/a0))/2
    dy = 0.
    if y < a:
        local_cost += (y-a-a*log(y/a))/2
        dy = (1-a/y)/2
    gradient = np.array([.5-a0/(2*q), dy-a0*(z/y)**2/(2*q), (a0/q)*(z/y)])
    direction = np.array([1., 1., -2.])
    if not np.all(np.isfinite(gradient)) or not np.all(np.isfinite(loss)):
        return fallback
    dual = np.linalg.lstsq(np.column_stack([gradient, direction]), loss, rcond=None)[0]
    multiplier, diagnostic = dual
    if multiplier < 0:
        multiplier, diagnostic = 0., loss @ direction / (direction @ direction)

    residual = loss - multiplier*gradient - diagnostic*direction
    xmax = _chi_upper(d-1, level*cutoff)/level
    ymax = (sqrt(xmax)+sqrt(t))**2
    base = multiplier*(cutoff-local_cost + gradient @ np.array([x, y, z]))
    parts = np.array([base, diagnostic*t, abs(residual[0])*xmax, abs(residual[1])*ymax,
                      abs(residual[2])*sqrt(xmax)*sqrt(ymax)])
    bound = parts.sum() + 100*np.finfo(float).eps*(1+np.abs(parts).sum())
    if not np.isfinite(bound) or bound <= 0 or bound >= n*fallback.radius**2/level:
        return fallback
    return Ball(first + weight*difference, sqrt(level*bound/n))


def _study_data(observations, covariance, n, log_failure):
    _validate_scales(n, log_failure)
    z = np.asarray(observations, dtype=float)
    gamma = np.asarray(covariance, dtype=float)
    if z.ndim != 2 or not all(z.shape) or gamma.shape != (z.shape[1], z.shape[1]):
        raise ValueError("expected d by m observations and an m by m covariance")
    if not np.all(np.isfinite(z)) or not np.all(np.isfinite(gamma)) or not np.allclose(gamma, gamma.T):
        raise ValueError("expected finite observations and a symmetric covariance")
    gamma = (gamma+gamma.T)/2
    np.linalg.cholesky(gamma)
    return z, gamma


def _many_study_calibration(d, gamma, log_failure):
    m = len(gamma)
    difference_map = np.eye(m)[:, 1:]
    difference_map[0, :] = -1
    contrast_cov = difference_map.T @ gamma @ difference_map
    design = np.zeros_like(gamma)
    design[1:, 1:] = contrast_cov
    cost = log_failure + log(2) + m*log(9)
    eps = 4*(sqrt(cost/d) + cost/d)
    zeta = eps * max(1., eigvalsh(design, gamma)[-1])
    return difference_map, contrast_cov, eps, zeta


def _many_study_weights(contrast_gram, gamma, contrast_cov, d, n, eps, zeta):
    estimated = gamma.copy()
    estimated[1:, 1:] += (n/d)*contrast_gram - contrast_cov
    if not np.all(np.isfinite(estimated)):
        return None
    try:
        lower = np.linalg.cholesky(estimated)
        inverse_ones = np.linalg.solve(lower.T, np.linalg.solve(lower, np.ones(len(gamma))))
    except np.linalg.LinAlgError:
        return None
    variance = 1/inverse_ones.sum()
    return variance*inverse_ones, (d/n)*(1+eps)*variance/(1-zeta)


def many_study_ball(observations, covariance, n, log_failure):
    """Row-independent Gaussian coordinates with a trusted first column and noise Gamma/n."""
    z, gamma = _study_data(observations, covariance, n, log_failure)
    d, m = z.shape
    fallback = Ball(z[:, 0].copy(), sqrt(gamma[0, 0]*_chi_upper(d, log_failure)/n))
    if m == 1:
        return fallback
    _, contrast_cov, eps, zeta = _many_study_calibration(d,gamma,log_failure)
    if zeta >= 1:
        return fallback
    with np.errstate(over="ignore", invalid="ignore"):
        contrasts = z[:, 1:] - z[:, [0]]
        contrast_gram = contrasts.T @ contrasts
    fit = _many_study_weights(contrast_gram,gamma,contrast_cov,d,n,eps,zeta)
    if fit is None:
        return fallback
    weights, radius2 = fit
    return Ball(z @ weights, sqrt(radius2))


def _negative_logdet_perspective(matrix, scale, constraints):
    """Epigraph expression for -scale*logdet(matrix/scale), also at scale zero."""
    size = matrix.shape[0]
    if size == 1:
        return cp.rel_entr(scale, matrix[0, 0])
    factor = cp.Variable((size, size))
    diagonal = cp.diag(factor)
    constraints += [factor[np.triu_indices(size, 1)] == 0,
                    cp.bmat([[matrix, factor], [factor.T, cp.diag(diagonal)]]) >> 0]
    return cp.sum(cp.rel_entr(cp.hstack([scale]*size), diagonal))


@lru_cache(maxsize=256)
def _pivot_cutoff(rows, first_rows, dimension, clean, level, budget):
    from scipy.special import multigammaln

    remaining = max(1/sqrt(rows), (dimension+1)/rows)
    tilt = 1-remaining
    half_shape = rows/2
    log_moment = (dimension*half_shape*(tilt*(log(half_shape)-1) - remaining*log(remaining))
                  + multigammaln(remaining*half_shape, dimension)
                  - multigammaln(half_shape, dimension)
                  - first_rows*clean*log(remaining)/2)
    return (budget + max(0., log_moment))/(tilt*level)


@lru_cache(maxsize=32)
def _fiber_template(mapping, count, v):
    difference_map = np.asarray(mapping)
    m, k = difference_map.shape
    diagnostic = cp.Parameter((k,k), symmetric=True)
    inverse = cp.Parameter((m,m), symmetric=True)
    normalizer = cp.Parameter()
    faces = [(cp.Parameter((m,m), symmetric=True), cp.Parameter()) for _ in range(count)]
    probabilities = cp.Variable(len(faces), nonneg=True)
    height = cp.Variable()
    constraints = [cp.sum(probabilities) == 1]
    total = np.zeros((m, m))
    for index, (penalty, cutoff) in enumerate(faces):
        p = probabilities[index]
        gram = cp.Variable((m, m), symmetric=True)
        central = cp.Variable((m, m), symmetric=True)
        entropy = _negative_logdet_perspective(central, p, constraints)
        cost = (cp.trace(inverse @ central) + v*(entropy+(normalizer-m)*p)
                + cp.trace(penalty @ (gram-central))) / 2
        constraints += [gram-central >> 0, cost <= cutoff*p,
                        difference_map.T @ gram @ difference_map == p*diagnostic]
        total = total + gram
    constraints.append(total-height*np.ones((m, m)) >> 0)
    problem = cp.Problem(cp.Maximize(height), constraints)
    return problem, diagnostic, inverse, normalizer, faces, total


def _fiber_weights(covariance, difference_map, diagnostic, faces, v):
    model = _fiber_template(tuple(map(tuple, difference_map)), len(faces), v)
    problem, H, inverse, normalizer, parameters, total = model
    H.value = diagnostic
    inverse.value = np.linalg.inv(covariance)
    normalizer.value = np.linalg.slogdet(covariance)[1] + len(covariance)*log(v)
    for (P, U), (penalty, cutoff) in zip(parameters, faces):
        P.value, U.value = penalty, cutoff
    m = len(covariance)
    problem.solve(solver="CLARABEL", warm_start=False, tol_gap_rel=1e-8, tol_gap_abs=1e-8,
                  tol_feas=1e-8, max_iter=500)
    if problem.status not in {cp.OPTIMAL, cp.OPTIMAL_INACCURATE} or total.value is None:
        return None
    inverse_ones = np.linalg.solve(total.value, np.ones(m))
    return inverse_ones/inverse_ones.sum()


@lru_cache(maxsize=32)
def _dual_template(mapping, v):
    difference_map = np.asarray(mapping)
    m, k = difference_map.shape
    inverse = cp.Parameter((m,m), symmetric=True)
    loss = cp.Parameter((m,m), symmetric=True)
    diagnostic = cp.Parameter((k,k), symmetric=True)
    penalty = cp.Parameter((m,m), symmetric=True)
    cutoff = cp.Parameter()
    multiplier = cp.Variable(nonneg=True)
    diagnostic_dual = cp.Variable((k, k), symmetric=True)
    shift = difference_map @ diagnostic_dual @ difference_map.T - loss
    domain = multiplier*inverse + 2*shift
    constraints = [multiplier*penalty/2 + shift >> 0]
    entropy = _negative_logdet_perspective(domain, multiplier, constraints)
    logdet_g = cp.Parameter()
    certificate = (multiplier*cutoff + cp.trace(diagnostic_dual @ diagnostic)
                   + v*(entropy-multiplier*logdet_g)/2)
    upper = cp.Variable(nonneg=True)
    constraints += [certificate <= upper]
    problem = cp.Problem(cp.Minimize(upper), constraints)
    return problem, multiplier, diagnostic_dual, inverse, loss, diagnostic, penalty, cutoff, logdet_g


def _face_upper(covariance, difference_map, diagnostic, weights, penalty, cutoff, v):
    m, k = difference_map.shape
    inverse = np.linalg.inv(covariance)
    loss = np.outer(weights, weights)
    logdet_g = np.linalg.slogdet(covariance)[1]
    problem, multiplier, diagnostic_dual, prec, obj, H, P, U, ld = _dual_template(
        tuple(map(tuple, difference_map)), v)
    prec.value, obj.value, H.value = inverse, loss, diagnostic
    P.value, U.value, ld.value = penalty, cutoff, logdet_g
    problem.solve(solver="CLARABEL", warm_start=False, tol_gap_rel=1e-8, tol_gap_abs=1e-8,
                  tol_feas=1e-8, max_iter=500)
    if multiplier.value is None or diagnostic_dual.value is None:
        return np.inf

    # A shift in the two dual multipliers repairs any small feasibility residual.
    alpha = float(multiplier.value)
    y = (diagnostic_dual.value + diagnostic_dual.value.T)/2
    shift_value = difference_map @ y @ difference_map.T - loss
    dd = difference_map @ difference_map.T
    slack = 1e-10 * max(1., abs(alpha), np.linalg.norm(y, ord=2))
    add = max(0., slack-alpha,
              (slack-eigvalsh(alpha*penalty/2+shift_value)[0])/eigvalsh(penalty/2+dd)[0],
              (slack-eigvalsh(alpha*inverse+2*shift_value)[0])/eigvalsh(inverse+2*dd)[0])
    alpha += add
    y = y + add*np.eye(k)
    shift_value = difference_map @ y @ difference_map.T - loss
    if eigvalsh(alpha*penalty/2+shift_value)[0] < 0:
        return np.inf
    cholesky = np.linalg.cholesky(inverse+2*shift_value/alpha)
    parts = np.array([alpha*cutoff, np.trace(y @ diagnostic),
                      -alpha*v*(2*np.log(np.diag(cholesky)).sum()+logdet_g)/2])
    return max(0., parts.sum() + 100*np.finfo(float).eps*(1+np.abs(parts).sum()))


def correlated_study_ball(observations, covariance, n, log_failure, valid_faces=None,
                          *, retain_all=False):
    """Critical-regime Gaussian rule for correlated studies, first column trusted.

    valid_faces lists the possible sets of guaranteed unbiased columns, including
    column zero in each set. For example [{0,1},{0,2}] promises that at least one of
    two auxiliaries is valid. None allows all external biases and retains every
    diagnostic, including bounded linear combinations of individually large biases.
    With a validity promise, retain_all keeps every column in the joint cost.
    """
    z, gamma = _study_data(observations, covariance, n, log_failure)
    d, m = z.shape
    faces = {frozenset({0})} if valid_faces is None else {frozenset(a) for a in valid_faces}
    if not faces or any(0 not in a or not a <= set(range(m)) for a in faces):
        raise ValueError("each allowable face must contain column zero and valid indices")
    faces = {a for a in faces if not any(b < a for b in faces)}
    budget = log_failure + (2*m+3)*log(2)
    fallback = Ball(z[:, 0].copy(), sqrt(gamma[0, 0]*_chi_upper(d, log_failure+log(2))/n))
    first_rows, rows = 2*m, d-2*m
    if m == 1 or rows < 2*(m+1):
        return fallback
    kept = list(range(m))
    if not retain_all and frozenset({0}) not in faces:
        scales = np.diag(gamma)[1:] + gamma[0, 0] - 2*gamma[0, 1:]
        threshold = max(scales)*_chi_upper(d, 3*log_failure+budget)/log_failure
        with np.errstate(over="ignore", invalid="ignore"):
            sizes = (n/log_failure)*np.sum((z[:, 1:] - z[:, [0]])**2, axis=0)
        kept = [0] + (np.flatnonzero(sizes <= threshold)+1).tolist()
    active = sorted((a for a in faces if a <= set(kept)), key=lambda a: tuple(sorted(a)))
    if not active or len(kept) == 1:
        return fallback
    local_g = gamma[np.ix_(kept, kept)]
    local_z = z[:, kept]
    difference_map = np.eye(len(kept))[:, 1:]
    difference_map[0, :] = -1
    with np.errstate(over="ignore", invalid="ignore"):
        diff = local_z[:, 1:] - local_z[:, [0]]
        diagnostic = (n/log_failure)*(diff.T @ diff)
    if not np.all(np.isfinite(diagnostic)) or eigvalsh(diagnostic)[0] <= 0:
        return fallback
    costs = []
    for face in active:
        indices = [kept.index(i) for i in sorted(face)]
        penalty = np.zeros_like(local_g)
        penalty[np.ix_(indices, indices)] = np.linalg.inv(local_g[np.ix_(indices, indices)])
        cutoff = _pivot_cutoff(rows, first_rows, len(kept), len(face), log_failure, budget)
        costs.append((penalty, cutoff))
    v = rows/log_failure
    try:
        weights = _fiber_weights(local_g, difference_map, diagnostic, costs, v)
        if weights is None or not np.isfinite(weights).all():
            return fallback
        bounds = [_face_upper(local_g, difference_map, diagnostic, weights, penalty, cutoff, v)
                  for penalty, cutoff in costs]
    except (cp.error.SolverError, np.linalg.LinAlgError, FloatingPointError):
        return fallback
    bound = max(bounds)
    if not np.isfinite(bound) or bound >= n*fallback.radius**2/log_failure:
        return fallback
    return Ball(local_z @ weights, sqrt(log_failure*bound/n))


def two_auxiliary_contact_ball(observations, covariance, n, log_failure, *, return_metadata=False):
    """Simultaneous two-label confidence ball with cached supporting-plane tests."""
    from finite_sample import contact_ball
    return contact_ball(observations, covariance, n, log_failure, return_metadata=return_metadata)


def original_observations_ball(samples, log_failure, valid_faces=None, known_covariance=None,
                               use_contact_test=False, truncation_scale=None, smoothing_sigma=None,
                               *, rng=None, pilot="practical", return_metadata=False):
    """Row-level experiment; see the simulation README for calibration and pilot sizes."""
    from finite_sample import raw_ball
    return raw_ball(samples, log_failure, valid_faces, known_covariance, use_contact_test,
                    truncation_scale, smoothing_sigma, rng=rng, pilot=pilot,
                    return_metadata=return_metadata)

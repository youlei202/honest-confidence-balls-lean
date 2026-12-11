"""One-auxiliary rules on a batch of observed squared discrepancies T."""
from functools import lru_cache
import json
from math import exp, isclose, log
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, elementwise
from scipy.special import expit
from scipy.stats import chi2, ncx2

CALIBRATION = Path(__file__).with_name('grid_calibration.json')
MIXTURE_WEIGHTS = (('robust_map_50', .5), ('robust_map_80', .8))
VAGUE_VARIANCE = 9.
TOLERANCE_FRACTION = .5


@lru_cache(None)
def grid():
    return [r for r in json.loads(CALIBRATION.read_text()) if r['margin'] == .05]


@lru_cache(None)
def calibration(d, L):
    delta = exp(-L)
    q = float(chi2.isf(delta, d))
    r = next((r for r in grid() if r['d'] == d and isclose(delta, r['delta'], rel_tol=1e-12)), None)
    best = r and r.get('best')
    if r is None:
        # Hwang--Casella cutoff at the trusted sphere, same rounding as item 1.
        a = 0.
        if d >= 4:
            fn = lambda v: (d-3)*np.arcsinh(np.sqrt(q/v)) - np.sqrt(q*v)
            a = np.floor(999.5*brentq(fn, 1e-12, 4*d+50))/1000
        return dict(mode='missing_row_stein_only', a=a, c2=q, kappa=None, trusted=q)
    mode = 'gated' if best and best['ratio'] < 1 else 'no_improvement_stein_only'
    return dict(mode=mode, a=r['a'], c2=r['c2'], trusted=q,
                kappa=best['kappa'] if best else None,
                gate=best['gate'] if best else None, w=best['w'] if best else None)


def stein_weight(T, a):
    # The weight at T=0 multiplies a zero displacement.
    return a / np.maximum(2*T, a) if a else np.zeros_like(T)


@lru_cache(None)
def sensitivity_radius(d, L, fraction):
    q = calibration(d, L)['trusted']
    lam = fraction**2*q/2
    # The triangle inequality supplies a finite bracket even in deep tails.
    return .5*brentq(lambda r: ncx2.sf(r, d, lam) - exp(-L), 0, (np.sqrt(q)+np.sqrt(lam))**2)


def mixture_components(T, d, prior_weight, vague_variance):
    if not (0 < prior_weight < 1 and vague_variance > 1):
        raise ValueError('mixture requires 0 < prior_weight < 1 and vague_variance > 1')
    v = vague_variance + 1
    log_odds = log(prior_weight/(1-prior_weight)) + .5*d*log(v/2) - T*(.5-1/v)
    p, p_vague = expit(log_odds), expit(-log_odds)
    weight = p*.5 + p_vague/v
    var_vague = vague_variance/v
    gap2 = 2*T*(.5-1/v)**2
    return weight, p, p_vague, gap2*p_vague**2/.5, gap2*p**2/var_vague, var_vague


def mixture_rule(T, d, L, prior_weight, vague_variance=VAGUE_VARIANCE):
    weight, p, pv, lam, lam_v, var_v = mixture_components(T, d, prior_weight, vague_variance)
    delta = exp(-L)
    q = calibration(d, L)['trusted']
    def residual(r, p, pv, lam, lam_v):
        return p*ncx2.sf(2*r, d, lam) + pv*ncx2.sf(r/var_v, d, lam_v) - delta
    # Each component's probability outside this endpoint is at most delta.
    hi = 1.001*np.maximum(.5*(np.sqrt(q)+np.sqrt(lam))**2,
                          var_v*(np.sqrt(q)+np.sqrt(lam_v))**2)
    sol = elementwise.find_root(residual, (np.zeros_like(T), hi), args=(p,pv,lam,lam_v),
                                tolerances=dict(xatol=1e-11, xrtol=1e-13, fatol=0., frtol=0.))
    if not np.all(sol.success):
        raise ArithmeticError('posterior mass inversion failed')
    return weight, sol.x


def rules(T, d, L, fraction=TOLERANCE_FRACTION, vague_variance=VAGUE_VARIANCE):
    """Yield a name, auxiliary weight and raw squared radius for each observation."""
    p = calibration(d, L)
    q = p['trusted']
    outer = stein_weight(T, p['a'])
    if p['mode'] == 'gated':
        inner = T <= p['gate']
        yield 'gated_stein', np.where(inner, p['w'], outer), np.where(inner, p['kappa'], p['c2'])
    else:
        yield 'gated_stein', outer, p['c2']
    yield 'stein_sphere', outer, q
    if d == 25 and isclose(exp(-L), .05, rel_tol=1e-12):
        inner = T <= 39
        yield 'gated_stein_certified', np.where(inner, 1/3, stein_weight(T, 17.66)), np.where(inner, 24.5, q)
        yield 'gated_fallback', np.where(inner, 1/3, 0.), np.where(inner, 24.5, chi2.isf(.001, d))
    pool = T <= q
    yield 'test_then_pool', .5*pool, np.where(pool, q/2, q)
    yield 'bias_tolerance', .5, sensitivity_radius(d, L, fraction)
    for name, w in MIXTURE_WEIGHTS:
        yield name, *mixture_rule(T, d, L, w, vague_variance)


def evaluate(x, diff, cfg):
    T = np.einsum('ij,ij->i', diff, diff)/2
    out = {}
    for name, w, r in rules(T, cfg['d'], cfg['L'], cfg.get('tolerance_fraction', TOLERANCE_FRACTION),
                            cfg.get('vague_variance', VAGUE_VARIANCE)):
        center = x + np.asarray(w)[..., None]*diff
        out[name] = np.stack((np.broadcast_to(r, T.shape), np.einsum('ij,ij->i', center, center)))
    return out

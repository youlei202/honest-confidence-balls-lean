"""Calibrate the gated one-auxiliary rule on a grid of (d, delta), n = 1.  Double precision; NOT a certificate.

For each (d, delta) and each inner weight w on a grid:
  outer branch: Stein-centred sphere at level 1 - delta + eta (eta = delta/500), constant a = 0.9995 * a0 rounded down
                to 3 decimals, a0 = Hwang-Casella cutoff at that radius;
  choose (gate, kappa) minimising kappa subject to
      (H) min over s of coverage(s) >= 1 - delta + margin*delta       (margin = 0.01 "tight", 0.05 "roomy")
      (both are tight at the optimum: the gate solves one equation, see solve_weight)
      (J) P_{b=0}(T <= gate and theta covered) >= 1 - delta.
Also reported: the zero-bias lower bound from the Gaussian-prior inequality (3) of lower_bound.md (its d = 25 instance
is checked in check_bracket.py), the second-order formula d/2 + sqrt(d/2) y_delta (lower_bound.md, section 4), the
trusted squared radius, and the range of s on which the small ball is reported and covers with probability >= 1 - delta.
Usage: calibrate_grid.py OUT.json [nproc]
"""
import json
import sys
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy import stats, optimize
from rule_family import Quad, hc_cutoff, min_coverage

WEIGHTS = sorted([round(x, 2) for x in np.arange(0.20, 0.501, 0.02)] + [1 / 3])


def lower_bound(d, delta):
    F = lambda x: stats.chi2.cdf(x, d)
    ks = np.linspace(0.05, 8.0, 1600)

    def G(q):
        top = (1 - delta) / F(2 * q)
        if top >= 1:
            return 1.0
        c = stats.chi2.ppf(top, d)
        return float((F(c / (1 + ks / 2)) * stats.chi2.sf(q * (2 + ks) / (1 + ks), d)).max()) - delta
    lo = stats.chi2.ppf(1 - delta, d) / 2 + 1e-6          # at q = chi2/2 the first inequality is vacuous
    hi = stats.chi2.ppf(1 - delta, d)
    if G(lo) <= 0:
        return float('nan')
    return float(optimize.brentq(G, lo, hi, xtol=1e-7))


def second_order(d, delta):
    zs = stats.norm.ppf(np.sqrt(delta))
    y = optimize.brentq(lambda y: stats.norm.cdf(y + 2 * zs) * stats.norm.cdf(y) - (1 - delta), 0, 40)
    return float(d / 2 + np.sqrt(d / 2) * y)


def kappa_joint(q, d, delta, w, gate, a, c2):
    """kappa at which P_{b=0}(T <= gate and covered) = 1 - delta; None if the gate itself is too small."""
    target = 1 - delta
    if stats.chi2.cdf(gate, d) <= target + 1e-13:
        return None
    hi = stats.chi2.ppf(1 - delta, d) * 2.5
    f = lambda k: q.parts(0.0, w, gate, k, a, c2)[0] - target
    if f(hi) < 0:
        return None
    return float(optimize.brentq(f, 1e-3, hi, xtol=1e-7))


def solve_weight(qc, d, delta, w, a, c2, margin):
    """Both constraints tight: gate* solves min_s coverage(gate, kappa_J(gate)) = 1 - delta + margin*delta.
    kappa_J decreases in the gate and the honest kappa increases, so the crossing is the minimiser of kappa."""
    target = 1 - delta + margin * delta
    g_lo = float(stats.chi2.ppf(1 - delta + 1e-4 * delta, d))
    g_hi = float(stats.chi2.ppf(1 - delta * 1e-4, d)) + 10.0

    def f(gate):
        k = kappa_joint(qc, d, delta, w, gate, a, c2)
        if k is None:
            return 1.0
        return min_coverage(qc, w, gate, k, a, c2, n0=33)[0] - target
    if f(g_lo) <= 0 or f(g_hi) >= 0:
        return None
    gate = float(optimize.brentq(f, g_lo, g_hi, xtol=1e-4))
    return gate, kappa_joint(qc, d, delta, w, gate, a, c2)


def calibrate(args):
    d, delta, margin = args
    qc = Quad(d, nz=64, nS=48)
    q = Quad(d)
    trusted = float(stats.chi2.ppf(1 - delta, d))
    eta = delta / 500
    c2 = float(stats.chi2.ppf(1 - delta + eta, d))
    a0 = float(hc_cutoff(d, c2))
    a = float(np.floor(0.9995 * a0 * 1000) / 1000)
    rows, best = [], None
    for w in WEIGHTS:
        r = solve_weight(qc, d, delta, w, a, c2, margin)
        if r is None or r[1] is None:
            continue
        gate, kappa = r
        rows.append(dict(w=float(w), gate=gate, kappa=kappa, ratio=float(np.sqrt(kappa / trusted))))
        if best is None or kappa < best['kappa']:
            best = dict(w=float(w), gate=gate, kappa=kappa)
    out = dict(d=d, delta=delta, margin=margin, trusted=trusted, c2=c2, eta=eta, a=a, a0=a0,
               lower=lower_bound(d, delta), second_order=second_order(d, delta), per_weight=rows)
    if best is not None:
        w, gate, kappa = best['w'], best['gate'], best['kappa']
        mc, at = min_coverage(q, w, gate, kappa, a, c2, n0=97)
        joint0 = q.parts(0.0, w, gate, kappa, a, c2)[0]
        fj = lambda s: q.parts(s, w, gate, kappa, a, c2)[0] - (1 - delta)
        s_joint = float(optimize.brentq(fj, 0.0, 12.0, xtol=1e-4)) if fj(0.0) > 0 > fj(12.0) else 0.0
        s_half = float(optimize.brentq(lambda s: q.p_small(s, gate) - 0.5, 1e-9, 80.0, xtol=1e-4))
        s_eta = float(optimize.brentq(lambda s: q.p_small(s, gate) - eta, 1e-9, 300.0, xtol=1e-4))
        out.update(best=dict(w=w, gate=gate, kappa=kappa, ratio=float(np.sqrt(kappa / trusted)),
                             ratio_lower=float(np.sqrt(out['lower'] / trusted)),
                             max_ratio=float(np.sqrt(c2 / trusted)), min_cov=mc, min_cov_at=at, joint0=joint0,
                             s_joint=s_joint, s_half=s_half, s_gate_below_eta=s_eta))
    return out


def main():
    path = sys.argv[1]
    nproc = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    tasks = [(d, delta, m) for m in (0.01, 0.05) for delta in (.05, .01, .001) for d in (5, 10, 25, 50, 100)]
    results = []
    with ProcessPoolExecutor(nproc) as ex:
        for r in ex.map(calibrate, tasks):
            results.append(r)
            b = r.get('best')
            print(f"d={r['d']:3d} delta={r['delta']:<6} margin={r['margin']}: trusted={r['trusted']:.4f} lower={r['lower']:.4f} "
                  f"2nd-order={r['second_order']:.4f} a={r['a']}" +
                  ("" if b is None else f" | w={b['w']:.3f} gate={b['gate']:.3f} kappa={b['kappa']:.4f} ratio={b['ratio']:.4f} "
                   f"(lower {b['ratio_lower']:.4f}, max {b['max_ratio']:.5f}) mincov={b['min_cov']:.6f}@{b['min_cov_at']:.2f} "
                   f"joint0={b['joint0']:.6f} s_joint={b['s_joint']:.3f} s_half={b['s_half']:.3f} s_eta={b['s_gate_below_eta']:.2f}"),
                  flush=True)
            json.dump(results, open(path, 'w'), indent=1)


if __name__ == '__main__':
    main()

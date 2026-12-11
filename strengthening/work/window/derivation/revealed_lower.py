"""Finite single-orbit lower bound from a paired-estimate error shell.

Units are those of REPORT.md, Section 1 (radii scaled by sqrt(n/L)). Rows report lower bounds on squared radii.
Run with PYTHONDONTWRITEBYTECODE=1 and a single BLAS thread.
"""
import argparse
import csv
import math
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.special import gammaln, ndtr

from finite import C, state


def candidate(d, raw_length, i, angle, verify=False):
    # E = paired anchor error. Y is the whitened biased residual. The
    # unscaled covariance cov(sqrt(L)E,sqrt(L)Y) is denoted by k.
    L = d
    variance = (49 / 410, 1 / 6)[i]
    diagnostic_variance = 1 / np.linalg.inv(C)[1-i, 1-i]
    k = (-79 / 820, -11 / 80)[i] / math.sqrt(diagnostic_variance)
    sigma = math.sqrt(1 - k*k / variance)
    m = math.sqrt(raw_length / diagnostic_variance)
    lo = angle
    hi = lo + 1 / (math.sqrt(d) + d*lo)
    assert 0 <= lo < hi < 1
    # Half for the reflection inequality. Half for G_2 >= 0.
    log_angular = (gammaln(d/2)-gammaln((d-1)/2)-math.log(math.pi)/2
                   + math.log(hi-lo) + ((d-3)/2)*math.log1p(-hi*hi))
    log_other = log_angular + math.log((ndtr(1.)-.5)/4)
    shell_width = 3.0
    def log_failure_margin(q):
        endpoint = d*q+shell_width
        log_chi = ((d/2-1)*math.log(endpoint)-endpoint/2
                   - (d/2)*math.log(2)-gammaln(d/2))
        return d+log_other+math.log(shell_width)+log_chi
    if log_failure_margin(1) <= .03:
        return 0., 0., hi, None
    q = brentq(lambda x: log_failure_margin(x)-.03,1,7,xtol=2e-14)
    r0 = math.sqrt(variance*q)
    r1 = math.sqrt(variance*(q+shell_width/d))
    # k<0, G1 belongs to [0,1], and cosine lies in [lo,hi].
    upper_projection = max(abs(m*lo+(k/variance)*r1),
                           abs(m*hi+(k/variance)*r0+sigma/math.sqrt(d)))
    perp_sq = m*m*(1-hi*hi)  # G2>=0, drop the remaining positive norm
    width = r0*r0*perp_sq/(perp_sq+upper_projection**2)
    if not verify:
        return width, q, hi, None
    with mp.workdps(50):
        a, b = mp.mpf(lo), mp.mpf(hi)
        margin = (d+mp.log(mp.mpf(shell_width))+(mp.mpf(d)/2-1)*mp.log(d*mp.mpf(q)+shell_width)
                  -(d*mp.mpf(q)+shell_width)/2-mp.mpf(d)*mp.log(2)/2-mp.loggamma(mp.mpf(d)/2)
                  +mp.loggamma(mp.mpf(d)/2)-mp.loggamma(mp.mpf(d-1)/2)-mp.log(mp.pi)/2
                  +mp.log(b-a)+mp.mpf(d-3)/2*mp.log(1-b*b)
                  +mp.log(mp.erf(1/mp.sqrt(2))/8))
        assert abs(margin-mp.mpf('.03')) < mp.mpf('1e-7')
        var = (mp.mpf(49)/410, mp.mpf(1)/6)[i]
        raw_k = (-mp.mpf(79)/820, -mp.mpf(11)/80)[i]
        h = (mp.mpf(1640)/447, mp.mpf(640)/149)[i]
        kk = raw_k*mp.sqrt(h)
        mm = mp.sqrt(mp.mpf(raw_length)*h)
        sig = mp.sqrt(1-kk*kk/var)
        p = max(abs(mm*a+kk/var*mp.sqrt(var*(mp.mpf(q)+mp.mpf(shell_width)/d))),
                abs(mm*b+kk/var*mp.sqrt(var*mp.mpf(q))+sig/mp.sqrt(d)))
        perp = mm*mm*(1-b*b)
        rewidth = var*mp.mpf(q)*perp/(perp+p*p)
        assert abs(rewidth-width) < mp.mpf('1e-12')
        return width, q, hi, float(margin)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--levels", nargs="+", type=int, default=[80,320,1280,5120,20480,100000])
    parser.add_argument("--z", nargs="+", type=float, default=[-1,1,2,3,4,6])
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    f = args.out.open('w') if args.out else sys.stdout
    writer = csv.writer(f)
    writer.writerow(['i','L','z','B','single_orbit_lower','angle_lo','angle_hi','chi_q','log_ratio_lb'])
    for L in args.levels:
        for i in (0,1):
            for z in args.z:
                _, b, _, _ = state(i, 1-(z+math.log(L)/2)/L)
                opt = minimize_scalar(lambda a: -candidate(L,b,i,a)[0], method="bounded",
                                      bounds=(0, .39), options=dict(xatol=1e-11))
                angle = opt.x
                width, q, hi, margin = candidate(L,b,i,angle,True)
                writer.writerow([i+1,L,z,b,width-1e-9,angle,hi,q,margin])
    if args.out:
        f.close()


if __name__ == '__main__':
    main()

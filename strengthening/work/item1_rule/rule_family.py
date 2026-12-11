"""One-auxiliary gated rule family: coverage and joint-success by quadrature (double precision; not a certificate).

Model: X ~ N(theta, I_d), Y ~ N(theta + b, I_d) independent, s = ||b||.  T = ||Y - X||^2 / 2.
Rule(d, w, gate, kappa, a, c2):
  T <= gate : ball centre X + w (Y - X), squared radius kappa            ("small ball")
  T >  gate : ball centre X + min(a/(2T), 1) (Y - X), squared radius c2   (Stein-centred sphere; a = 0 gives the
              sphere about X)
Reduction (rotate b onto the first axis; the midpoint (X + Y)/2 is independent of Y - X):
  D = (Y - X)/sqrt2 = (w1, Zperp), w1 = s/sqrt2 + z, z ~ N(0,1), S = ||Zperp||^2 ~ chi2_{d-1}, T = w1^2 + S.
  centre - theta = V/sqrt2 + sqrt2 g D + b/2, V ~ N(0, I_d) independent of D, g = omega - 1/2,
  so 2 ||centre - theta||^2 | D ~ noncentral chi2_d( (2 g w1 + s/sqrt2)^2 + 4 g^2 S ).
"""
import numpy as np
from scipy import stats


class Quad:
    def __init__(self, d, nz=120, nS=90, zmax=9.5, tail=1e-15):
        self.d = d
        gz, wz = np.polynomial.legendre.leggauss(nz)
        self.z = gz * zmax
        self.wz = wz * zmax * stats.norm.pdf(self.z)
        self.gs, self.ws = np.polynomial.legendre.leggauss(nS)
        self.smax = float(stats.chi2.isf(tail, d - 1))

    def _branch(self, s, lo, hi, omega_fn, r2):
        d = self.d
        w1 = s / np.sqrt(2) + self.z
        S = lo[:, None] + (hi - lo)[:, None] * (self.gs[None, :] + 1) / 2
        wS = (hi - lo)[:, None] / 2 * self.ws[None, :] * stats.chi2.pdf(S, d - 1)
        T = w1[:, None] ** 2 + S
        g = omega_fn(T) - 0.5
        lam = (2 * g * w1[:, None] + s / np.sqrt(2)) ** 2 + 4 * g * g * S
        return float((self.wz[:, None] * wS * stats.ncx2.cdf(2 * r2, d, np.maximum(lam, 1e-14))).sum())

    def parts(self, s, w, gate, kappa, a, c2):
        """Return (P(small ball and covered), P(outer branch and covered))."""
        w1 = s / np.sqrt(2) + self.z
        star = np.clip(gate - w1 ** 2, 0.0, self.smax)
        zero = np.zeros_like(star)
        top = np.full_like(star, self.smax)
        inner = self._branch(s, zero, star, lambda T: np.full_like(T, w), kappa)
        outer = self._branch(s, star, top, lambda T: np.minimum(a / (2 * np.maximum(T, 1e-300)), 1.0), c2)
        return inner, outer

    def coverage(self, s, w, gate, kappa, a, c2):
        i, o = self.parts(s, w, gate, kappa, a, c2)
        return i + o

    def p_small(self, s, gate):
        return float(stats.ncx2.cdf(gate, self.d, s * s / 2)) if s > 0 else float(stats.chi2.cdf(gate, self.d))


def hc_cutoff(d, c2):
    """Root a0 of (d-3) asinh(c/sqrt(a)) = c sqrt(a)  (Hwang & Casella, Theorem 3.1, equation (3.1)); needs d >= 4."""
    from scipy import optimize
    c = np.sqrt(c2)
    f = lambda a: (d - 3) * np.arcsinh(c / np.sqrt(a)) - c * np.sqrt(a)
    return optimize.brentq(f, 1e-6, 4.0 * d + 50.0)


def min_coverage(q, w, gate, kappa, a, c2, smax=None, n0=49):
    """Minimum of coverage over s in [0, smax] by a grid and golden refinement around the grid minimum."""
    from scipy import optimize
    d = q.d
    if smax is None:
        smax = 2.0 * np.sqrt(2 * gate) + 6.0
    grid = np.linspace(0.0, smax, n0)
    vals = np.array([q.coverage(s, w, gate, kappa, a, c2) for s in grid])
    k = int(vals.argmin())
    lo, hi = grid[max(k - 1, 0)], grid[min(k + 1, n0 - 1)]
    res = optimize.minimize_scalar(lambda s: q.coverage(s, w, gate, kappa, a, c2), bounds=(lo, hi), method='bounded',
                                   options={'xatol': 1e-3})
    if res.fun < vals[k]:
        return float(res.fun), float(res.x)
    return float(vals[k]), float(grid[k])

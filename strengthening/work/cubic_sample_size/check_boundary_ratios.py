# log f_S(y)/phi(y) at n=L^3, y=sqrt(L), v=sqrt(L/n): exponential row (Gamma) smoothed, unsmoothed; Gaussian smoothed
import numpy as np
from scipy.special import gammaln
from scipy import integrate
def logf0(y, n):  # density of n^{-1/2} sum (X-1), X~Exp(1)
    x = n + np.sqrt(n)*y
    out = np.full_like(np.asarray(y, float), -np.inf)
    ok = x > 0
    out[ok] = 0.5*np.log(n) + (n-1)*np.log(x[ok]) - x[ok] - gammaln(n)
    return out
for L in [100.0, 1000.0, 10000.0]:
    n = L**3; y = np.sqrt(L); v = np.sqrt(L/n)
    lphi = -0.5*np.log(2*np.pi) - y*y/2
    unsm = logf0(np.array([y]), n)[0] - lphi
    g = np.linspace(-12, 12, 200001); w = np.exp(-g*g/2)/np.sqrt(2*np.pi)
    vals = np.exp(logf0(y - np.sqrt(v)*g, n) - lphi) * w
    sm = np.log(integrate.simpson(vals, x=g))
    gs = -0.5*np.log(1+v) + y*y*v/(2*(1+v))
    print(f"L={L:7.0f}  unsmoothed {unsm:.6f}  smoothed {sm:.6f}  gaussian smoothed {gs:.6f}")

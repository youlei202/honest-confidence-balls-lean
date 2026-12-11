"""Independent evaluation of the transition-window constants claimed in ../derivation/REPORT.md (part 3), written from
the formulas of the supplement (lb:radial) and the report's definitions, without reading ../derivation/check_constants.py.
Checks: (A) contact (B*, H*, t) per label; (B) the constants A, Q, h, k, r, lambda, U, V, d_0, d_1, a, b', C*, z_c;
(C) the claimed leading prefactor of the exact Gram density against the exact density at growing L (d = L);
(D) the two Gaussian integrals of the local test by direct numerical integration.
Coordinates for H: (H11, H12, H22) with Lebesgue measure; derivatives in these coordinates."""
import sys
import mpmath as mp
import numpy as np
from scipy import optimize
mp.mp.dps = 40
G = mp.matrix([[1, mp.mpf(1)/20, 0], [mp.mpf(1)/20, mp.mpf(1)/8, mp.mpf(1)/40], [0, mp.mpf(1)/40, mp.mpf(1)/5]])
D = mp.matrix([[-1, -1], [1, 0], [0, 1]])
C = D.T * G * D
Ci = C**-1
detC = mp.det(C)
hh = [Ci[0, 0], Ci[1, 1]]
v = mp.mpf(1)

def Hm(x):
    return mp.matrix([[x[0], x[1]], [x[1], x[2]]])

def zax(x, j):
    H = Hm(x); e = Ci[:, j]
    return (e.T * H * e)[0]

def Wc(x):
    H = Hm(x)
    return (mp.fsum([Ci[i, j] * H[j, i] for i in range(2) for j in range(2)]) - 2*v - v*mp.log(mp.det(H)/detC/v**2))/2

def theta(xx):          # maximiser of x u + (v/2) log(1-u^2)
    return 2*xx/(v + mp.sqrt(v*v + 4*xx*xx))

def Av(xx):
    u = theta(xx)
    return xx*u + (v/2)*mp.log(1 - u*u)

def N(x, b, j):         # rate of the diagnostic Gram when column j is biased with squared length b
    return Wc(x) + b*hh[j]/2 - Av(mp.sqrt(b*zax(x, j)))

def b0(x, j):
    return (zax(x, j) - v*hh[j])/hh[j]**2

def grad(f, x, eps=mp.mpf(10)**-12):
    return [ (f([x[k] + (eps if k == i else 0) for k in range(len(x))]) - f([x[k] - (eps if k == i else 0) for k in range(len(x))]))/(2*eps) for i in range(len(x))]

def hess(f, x, eps=mp.mpf(10)**-9):
    n = len(x); Hs = mp.zeros(n)
    for i in range(n):
        for j in range(i, n):
            def sh(si, sj):
                y = list(x); y[i] += si*eps; y[j] += sj*eps; return f(y)
            val = (sh(1, 1) - sh(1, -1) - sh(-1, 1) + sh(-1, -1))/(4*eps*eps) if i != j else (f([x[k] + (eps if k == i else 0) for k in range(n)]) - 2*f(x) + f([x[k] - (eps if k == i else 0) for k in range(n)]))/(eps*eps)
            Hs[i, j] = Hs[j, i] = val
    return Hs

def contact(i):
    """label i in {1,2}: nominal bias column f = 2-i (0-based index of the other), competing bias column i-1."""
    jf, ji = 2 - i, i - 1
    # crude start by SLSQP in double precision
    Cn = np.array(C.tolist(), float); Cin = np.linalg.inv(Cn); hn = [Cin[0, 0], Cin[1, 1]]
    def Wn(x):
        H = np.array([[x[0], x[1]], [x[1], x[2]]]); return (np.trace(Cin@H) - 2 - np.log(np.linalg.det(H)/np.linalg.det(Cn)))/2
    def zn(x, j):
        H = np.array([[x[0], x[1]], [x[1], x[2]]]); e = Cin[:, j]; return e@H@e
    def An(xx):
        u = 2*xx/(1 + np.sqrt(1 + 4*xx*xx)); return xx*u + .5*np.log(1 - u*u)
    def Nn(x, b, j): return Wn(x) + b*hn[j]/2 - An(np.sqrt(max(b*zn(x, j), 0)))
    def Jn(x, j):
        b = max((zn(x, j) - hn[j])/hn[j]**2, 0.0); return Nn(x, b, j)
    best = None
    ef = Cn[:, jf]
    for B0 in (2.0, 4.0, 6.0, 8.0, 9.0):
        for sc in (0.15, 0.3, 0.6):
            # start near the nominal mean Gram C + sc*B0*(C e_f)(C e_f)'/... kept positive definite
            Hs = Cn + sc*B0*np.outer(ef, ef)/ (ef@Cin@ef)
            x0 = [Hs[0, 0], Hs[0, 1], Hs[1, 1], B0]
            res = optimize.minimize(lambda y: -y[3], x0, method='SLSQP', options={'maxiter': 800, 'ftol': 1e-15},
                                    constraints=[{'type': 'ineq', 'fun': lambda y: 1 - Nn(y[:3], y[3], jf)},
                                                 {'type': 'ineq', 'fun': lambda y: 1 - Jn(y[:3], ji)},
                                                 {'type': 'ineq', 'fun': lambda y: y[0]*y[2] - y[1]**2 - 1e-6}])
            ok = (1 - Nn(res.x[:3], res.x[3], jf) > -1e-7) and (1 - Jn(res.x[:3], ji) > -1e-7) and res.x[0]*res.x[2] - res.x[1]**2 > 0
            if ok and (best is None or res.x[3] > best[3]): best = res.x
    x = [mp.mpf(float(t)) for t in best[:3]]; B = mp.mpf(float(best[3]))
    N0 = lambda xx, BB: N(xx, BB, jf)
    J1 = lambda xx: N(xx, b0(xx, ji), ji)
    g0 = grad(lambda y: N0(y, B), x); g1 = grad(J1, x)
    t = -mp.fsum(a*b for a, b in zip(g1, g0))/mp.fsum(a*a for a in g0)
    def F(a1, a2, a3, BB, tt):
        xx = [a1, a2, a3]
        gN = grad(lambda y: N0(y, BB), xx); gJ = grad(J1, xx)
        return [N0(xx, BB) - 1, J1(xx) - 1] + [gJ[k] + tt*gN[k] for k in range(3)]
    sol = mp.findroot(F, (x[0], x[1], x[2], B, t), tol=mp.mpf(10)**-25, maxsteps=60)
    return [sol[0], sol[1], sol[2]], sol[3], sol[4], jf, ji

def constants(i, verbose=True):
    x, B, t, jf, ji = contact(i)
    N0 = lambda y: N(y, B, jf)
    bb = b0(x, ji)
    n = mp.matrix(grad(N0, x)); nn = mp.norm(n)
    # orthonormal frame of n-perp in R^3
    e1 = mp.matrix([n[1], -n[0], 0]); e1 /= mp.norm(e1)
    e2 = mp.matrix([n[1]*e1[2] - n[2]*e1[1], n[2]*e1[0] - n[0]*e1[2], n[0]*e1[1] - n[1]*e1[0]]); e2 /= mp.norm(e2)
    E = mp.matrix(3, 2); E[:, 0] = e1; E[:, 1] = e2
    HN0 = hess(N0, x)
    f1 = lambda y: N([y[0], y[1], y[2]], y[3], ji)
    H1 = hess(f1, x + [bb])
    A = E.T*HN0*E; Q = E.T*H1[:3, :3]*E; h = E.T*H1[:3, 3]; k = H1[3, 3]
    R = (Q + t*A)/(1 + t); r = (h.T*R**-1*h)[0]
    lam = (1 + 1/t)*(1/k - 1/r) if r > k else mp.mpf(0)
    U = R - lam*h*h.T/(1 + t); V = R + t*lam*h*h.T/(1 + t)
    detH = x[0]*x[2] - x[1]**2
    def dj(b, j):
        th = theta(mp.sqrt(b*zax(x, j)))
        return v**mp.mpf(1.5)/(2*(2*mp.pi)**mp.mpf(1.5)*detH**mp.mpf(1.5)*nn*mp.sqrt(1 - th**4)), th
    d0, th0 = dj(B, jf); d1, th1 = dj(bb, ji)
    a = 2*mp.pi*d0/mp.sqrt(mp.det(U)); bp = 2*mp.pi*d1/(t*mp.sqrt(mp.det(V)))
    Cs = a**(t/(1 + t))*bp**(1/(1 + t)); zc = -mp.log(Cs)
    if verbose:
        print(f"label {i}: B*={mp.nstr(B,14)} sqrt={mp.nstr(mp.sqrt(B),10)} H*=({mp.nstr(x[0],12)}, {mp.nstr(x[1],12)}, {mp.nstr(x[2],12)}) b0={mp.nstr(bb,13)} t={mp.nstr(t,13)}")
        print(f"   r/k={mp.nstr(r/k,13)} lambda={mp.nstr(lam,8)} LF variance lambda/(1-k lambda)={mp.nstr(lam/(1-k*lam),11)}  detU={mp.nstr(mp.det(U),8)} detV={mp.nstr(mp.det(V),8)} eig(A)>0: {all(e>0 for e in mp.eigsy(A,eigvals_only=True))}")
        print(f"   d0={mp.nstr(d0,10)} d1={mp.nstr(d1,10)} a={mp.nstr(a,10)} b'={mp.nstr(bp,10)}  C*={mp.nstr(Cs,18)}  z_c={mp.nstr(zc,18)}")
        rho_p = grad(lambda y: N(x, y[0], jf), [B])[0]/(1 + 1/t)
        print(f"   rho'(B*)=dN/dB/(1+w), w=1/t: {mp.nstr(rho_p,10)}  beta=1/(2 rho')={mp.nstr(1/(2*rho_p),8)}")
    return dict(x=x, B=B, t=t, jf=jf, ji=ji, b0=bb, A=A, Q=Q, h=h, k=k, lam=lam, U=U, V=V, d0=d0, d1=d1, a=a, bp=bp, C=Cs, zc=zc, n=n, th=(th0, th1))

def log_exact_density(x, b, j, L):
    """log density of H=(H11,H12,H22) at d=L (v=1) when column j has squared mean length b (units L/n)."""
    d = L
    H = Hm(x); detH = mp.det(H)
    trCH = mp.fsum([Ci[p, q]*H[q, p] for p in range(2) for q in range(2)])
    lg2 = mp.log(mp.pi)/2 + mp.loggamma(mp.mpf(d)/2) + mp.loggamma(mp.mpf(d)/2 - mp.mpf(1)/2)
    logp0 = (mp.mpf(d) - 3)/2*mp.log(detH) - L*trCH/2 - d*mp.log(2) - mp.mpf(d)/2*mp.log(detC/mp.mpf(L)**2) - lg2
    tt = L*mp.sqrt(b*zax(x, j))
    # log psi_d(tt), psi_d(t)=c_d int_{-1}^1 e^{tu}(1-u^2)^{(d-3)/2}du
    m = (mp.mpf(d) - 3)/2
    u0 = mp.findroot(lambda u: tt - 2*m*u/(1 - u*u), theta(tt/L))
    peak = tt*u0 + m*mp.log(1 - u0*u0)
    curv = 2*m*(1 + u0*u0)/(1 - u0*u0)**2
    sg = 1/mp.sqrt(curv)
    lo, hi = max(-1 + mp.mpf(10)**-30, u0 - 14*sg), min(1 - mp.mpf(10)**-30, u0 + 14*sg)
    integ = mp.quad(lambda u: mp.exp(tt*u + m*mp.log(1 - u*u) - peak), mp.linspace(lo, hi, 9))
    logc = mp.loggamma(mp.mpf(d)/2) - mp.log(mp.pi)/2 - mp.loggamma((mp.mpf(d) - 1)/2)
    logpsi = logc + peak + mp.log(integ)
    return logp0 - L*b*hh[j]/2 + logpsi

if __name__ == '__main__':
    res = {}
    for i in (1, 2):
        res[i] = constants(i)
    print("equal constants across labels:", mp.nstr(res[1]['C'] - res[2]['C'], 5))
    print("\n(C) exact density versus the claimed leading form  L^{3/2} * v^{3/2}/(2 (2pi)^{3/2} |H|^{3/2} sqrt(1-theta^4)) * exp(-L N):")
    for i in (1, 2):
        c = res[i]; x = c['x']; detH = x[0]*x[2] - x[1]**2
        for (b, j, name, th) in ((c['B'], c['jf'], 'nominal', c['th'][0]), (c['b0'], c['ji'], 'competing', c['th'][1])):
            row = []
            for L in (10**3, 10**4, 10**5, 10**6):
                le = log_exact_density(x, b, j, L)
                la = mp.mpf(1.5)*mp.log(L) + mp.log(1/(2*(2*mp.pi)**mp.mpf(1.5)*detH**mp.mpf(1.5)*mp.sqrt(1 - th**4))) - L*N(x, b, j)
                row.append(f"L={L:.0e}: {mp.nstr(le - la, 6)}")
            print(f"   label {i} {name}: log(exact/claimed): " + "; ".join(row))
    print("\n(D) local test integrals by direct numerical integration (label 1):")
    c = res[1]; t = c['t']; A = c['A']; Q = c['Q']; h = c['h']; k = c['k']; lam = c['lam']
    M = (Q - lam*h*h.T - A)/(2*(1 + t)); cc = mp.log(c['a']/c['bp'])/(1 + t)
    quad2 = lambda f: mp.quad(lambda y1: mp.quad(lambda y2: f(mp.matrix([y1, y2])), [-mp.inf, 0, mp.inf]), [-mp.inf, 0, mp.inf])
    mp.mp.dps = 20
    nom = quad2(lambda y: c['d0']*mp.exp(-(cc + (y.T*M*y)[0]) - (y.T*A*y)[0]/2))
    print(f"   nominal rejection mass: numeric {mp.nstr(nom,12)}; closed form a e^-c = {mp.nstr(c['a']*mp.exp(-cc),12)}; C* = {mp.nstr(c['C'],12)}")
    for g in (0, 0.2, 0.5, 1.0):
        g = mp.mpf(g)
        com = quad2(lambda y: c['d1']/t*mp.exp(t*(cc + (y.T*M*y)[0]) - ((y.T*Q*y)[0] + 2*g*(h.T*y)[0] + k*g*g)/2))
        print(f"   competing acceptance mass at g={mp.nstr(g,3)}: numeric {mp.nstr(com,12)}")

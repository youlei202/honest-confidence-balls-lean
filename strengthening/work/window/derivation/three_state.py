"""A finite three-orbit lower bound from rectangular sets of full Grams.

All data-law calculations use mpmath. SLSQP supplies a candidate feasible
true-face witness, which need not be optimal. The calculation checks the
density and loss bounds at that actual witness.
"""
import argparse
from itertools import product

import mpmath as mp
import numpy as np
from scipy.optimize import minimize



def mvec(values):
    return mp.matrix([mp.mpf(str(x)) for x in values])


def mat2(v):
    return mp.matrix([[v[0], v[1]], [v[1], v[2]]])


def unpack_full(v):
    return mp.matrix([[v[0],v[1],v[2]], [v[1],v[3],v[4]], [v[2],v[4],v[5]]])


def yield_vertices(mid, axes):
    for signs in product((-1, 1), repeat=axes.cols):
        yield mid + axes*mp.matrix(signs)


def invsqrt(matrix):
    values, basis = mp.eigsy(matrix)
    return basis*mp.diag([1/mp.sqrt(val) for val in values])*basis.T


def make_candidate(h, comp, cov, design, ncol, slack):
    h = np.array(h.tolist(), dtype=float)
    comp = np.array(list(comp),dtype=float)
    inv_h = np.linalg.inv(h)
    cov = np.array(cov.tolist(),dtype=float)
    cinv = np.linalg.inv(cov)
    e = np.array(list(design[:, ncol]),dtype=float)
    direction = cinv@e
    hscalar = direction@e

    def prof(params):
        a, z1, z2, _ = params
        s = np.array([[a,z1,z2],[z1,h[0,0],h[0,1]],[z2,h[0,1],h[1,1]]])
        det = np.linalg.det(s)
        if det <= 0:
            return 1e3 - det
        radial = max(1, (direction@s@direction)/hscalar)
        return (np.trace(cinv@s)-3 - np.log(det/np.linalg.det(cov))
                -(radial-1-np.log(radial)))/2

    def objective(params):
        mix = comp + params[-1]*(params[:3]-comp)
        return -mix[0] + mix[1:]@inv_h@mix[1:]

    fitted = minimize(objective, np.array([1.,0.,0.,.5]), method="SLSQP",
                      bounds=((.01,8),(-8,8),(-8,8),(.01,.99)),
                      constraints=[dict(type="ineq", fun=lambda x: 1-slack-prof(x))],
                      options=dict(maxiter=300, ftol=1e-12))
    if prof(fitted.x) > 1-slack/2:
        raise ArithmeticError(fitted.message)
    return mvec(fitted.x[:3]), mp.mpf(str(fitted.x[-1]))


def one_case(label, L, z, digits, fine=False, cells=192, tiny_prior=False):
    mp.mp.dps = digits
    half = mp.mpf('0.5')
    s = mp.mpf(191)/2235
    alpha = [mp.mpf(1320)/2235,mp.mpf(790)/2235]
    C = mp.matrix([[mp.mpf(41)/40,mp.mpf(39)/40],[mp.mpf(39)/40,mp.mpf(6)/5]])
    G = mp.matrix([[s,0,0],[0,C[0,0],C[0,1]],[0,C[1,0],C[1,1]]])
    I = mp.eye(2)
    means = mp.matrix([[alpha[0],alpha[1]],[1,0],[0,1]])
    nominal = 2-label
    competing = 1-nominal
    rho = 1-(z+mp.log(L)/2)/L

    def factory(cov, mean):
        dim = cov.rows
        inv = cov**-1
        direction = inv*mean
        hscalar = (mean.T*direction)[0]
        def rate(S, b):
            zz = (direction.T*S*direction)[0]
            r = mp.sqrt(1+4*b*zz)
            trace = sum(inv[j,k]*S[k,j] for j in range(dim) for k in range(dim))
            return (trace-dim -mp.log(mp.det(S)/mp.det(cov)) + b*hscalar
                    -(r-1+mp.log(2/(r+1))))/2
        def profile(S):
            return max(0, ((direction.T*S*direction)[0]-hscalar)/hscalar**2)
        def tilt(S, b):
            zeta = mp.sqrt(b*(direction.T*S*direction)[0])
            return 2*zeta/(1+mp.sqrt(1+4*zeta**2))
        return rate, profile, tilt

    N, _, tiltN = factory(C, I[:, nominal])
    J, bstar, _ = factory(C, I[:, competing])
    ni, profile, tilti = factory(G, means[:, nominal])
    nf, _, tiltf = factory(G, means[:, competing])

    def gradient(f, coords):
        return mp.matrix([mp.diff(f,tuple(coords),tuple(int(j==m) for m in range(len(coords))))
                          for j in range(len(coords))])
    def hessian(f, coords):
        return mp.matrix([[mp.diff(f,tuple(coords),tuple(int(j==m)+int(k==m) for m in range(len(coords))))
                           for k in range(len(coords))] for j in range(len(coords))])
    def equations(a,c,e,B,t):
        d = (a,c,e)
        H = mat2(d)
        b = bstar(H)
        n = gradient(lambda *y: N(mat2(y),B),d)
        f = gradient(lambda *y: J(mat2(y),b),d)
        return (*list(f+t*n), N(H,B)-rho, J(H,b)-rho)
    seed = (2.708,-.962,3.759,9.918,1.) if label==1 else (3.211,-.962,3.170,8.472,1.)
    solved = mp.findroot(equations,seed)
    d, B, t = solved[:3,:], solved[3], solved[4]
    H = mat2(d)
    b = bstar(H)
    n = gradient(lambda *y: N(mat2(y),B),d)
    Z = mp.matrix([[ -n[1]/n[0], -n[2]/n[0]], [1,0], [0,1]])
    mix = lambda *y: (t*N(mat2(y),B)+J(mat2(y),b))/(1+t)
    tang = Z*invsqrt(Z.T*hessian(mix,d)*Z)
    Haxes = mp.matrix(3)
    Haxes[0,0] = 1/(L*n[0])
    Haxes[:,1:3] = tang/mp.sqrt(L)
    vec = C**-1 * I[:,competing]
    align = 2*b/(1+mp.sqrt(1+4*b*(vec.T*H*vec)[0]))
    cross = alpha[competing]*align*H*vec
    af = mp.matrix([s+alpha[competing]**2*b, *list(cross)])
    ai, p = make_candidate(H, af, G, means, nominal, max(0.00001, 12*float(mp.log(L)/L)**.5))
    cat = lambda extra: mp.matrix(list(extra)+list(d))
    full_i, full_f = cat(ai),cat(af)
    b_i = profile(unpack_full(full_i))
    ext_hess = hessian(lambda *v: nf(unpack_full(v),b), full_f)
    extra_axes = invsqrt(ext_hess[:3,:3])/mp.sqrt(L)
    shift = -(ext_hess[:3,:3]**-1)*ext_hess[:3,3:]*Haxes
    # Haxes is shared. Each column of the extra box is one curvature-scaled standard deviation.
    frame_f = mp.matrix(6); frame_i=mp.matrix(6)
    for frame in (frame_f,frame_i):
        frame[:3,3:] = extra_axes
        frame[3:,:3] = Haxes
    frame_f[:3,:3] = shift
    hvol = 8*abs(mp.det(Haxes))
    extra_vol = 8*abs(mp.det(extra_axes))

    def mass(mid, axes, unpack, rate, tilt, length, dim, vol):
        # At every vertex the fixed-b rate is evaluated at full precision.
        # Convexity gives a common upper bound on the entire parallelepiped.
        vertices = [unpack(v) for v in yield_vertices(mid, axes)]
        ref = unpack(mid)
        ch = mp.cholesky(ref)**-1
        quot = [mp.eigsy(ch*vertex*ch.T,eigvals_only=True) for vertex in vertices]
        qmin, qmax = min(val[0] for val in quot), max(val[dim-1] for val in quot)
        assert qmin>0
        rate_max = max(rate(v,length) for v in vertices)
        det_max = mp.det(ref)*qmax**dim
        theta_min = min(tilt(v,length) for v in vertices)
        theta_max = max(tilt(v,length) for v in vertices)
        # Integrate a Gaussian lower envelope for the angular density.
        unit = (4 if fine else 1)*(1-theta_max**2)/mp.sqrt(L*(1+theta_max**2))
        u = theta_max+unit
        assert 0 < theta_min-unit < u < 1
        curvature = (1+u**2)/(1-u**2)**2
        integral = (mp.sqrt(2*mp.pi/(L*curvature))*mp.erf(unit*mp.sqrt(L*curvature/2))
                    if fine else 2*unit*mp.exp(-L*curvature*unit**2/2))
        log_sphere = (mp.loggamma(mp.mpf(L)/2)-mp.loggamma(mp.mpf(L-1)/2)
                      -mp.log(mp.pi)/2 + mp.log(integral)
                      -mp.mpf('1.5')*mp.log(1-(theta_min-unit)**2))
        lgamma = dim*(dim-1)*mp.log(mp.pi)/4 + sum(mp.loggamma(mp.mpf(L-j)/2) for j in range(dim))
        log_const = dim*L/2*mp.log(mp.mpf(L)/2)-lgamma-mp.mpf(dim*L)/2
        log_pref = log_const-(dim+1)*mp.log(det_max)/2+log_sphere
        return L*(1-rate_max)+log_pref+mp.log(vol), qmin, log_pref, qmax

    gap = mp.mpf(0)
    if not fine:
        nom, _, _, _ = mass(d,Haxes,mat2,N,tiltN,B,2,hvol)
        fa, kf, _, _ = mass(full_f,frame_f,unpack_full,nf,tiltf,b,3,hvol*extra_vol)
        tr, ki, _, _ = mass(full_i,frame_i,unpack_full,ni,tilti,b_i,3,hvol*extra_vol)
        # Prior on fixed lengths: 0.49 nominal, 0.02 strict true, 0.49 competing.
        log_fail = min(nom+mp.log(mp.mpf('.49')), tr+mp.log(mp.mpf('.01')),fa+mp.log(mp.mpf('.245')))
    else:
        X, Y, T = 10, 4, 4
        extents = mp.diag([X,Y,Y,T,T,T])
        jac = abs(mp.det(Haxes))
        extra_jac = abs(mp.det(extra_axes))
        _, kn, pref_n, _ = mass(d,Haxes*extents[:3,:3],mat2,N,tiltN,B,2,jac)
        _, kf, pref_f, maxf = mass(full_f,frame_f*extents,unpack_full,nf,tiltf,b,3,jac*extra_jac)
        tr, ki, _, maxi = mass(full_i,frame_i*extents,unpack_full,ni,tilti,b_i,3,jac*extra_jac*(2*T)**3)
        # A margin of order 1/sqrt(L) controls the random perpendicular cross term.
        gap = 1/mp.sqrt(L)
        miss = 1-max(maxi*ai[0],maxf*af[0])/((L-2)*gap)
        assert miss > 0
        strict_prior = mp.mpf('0.000001') if tiny_prior else mp.mpf('.002')
        test_prior = (1-strict_prior)/2
        log_nom = L*(1-rho)+pref_n+mp.log(jac)+mp.log(test_prior)
        extra_int = mp.sqrt(2*mp.pi)*kf*mp.erf(T/(mp.sqrt(2)*kf))
        log_alt = (L*(1-rho)+pref_f+mp.log(jac*extra_jac)+3*mp.log(extra_int)
                   +mp.log(test_prior*miss))
        # The true witness bounds every unsafe action on every H in the box.
        # This check ensures its uniform lower density exceeds the nominal
        # envelope even at its maximum (the negative quadratic can be dropped).
        if tr + mp.log(strict_prior*miss) < log_nom+X:
            raise ArithmeticError("Insufficient true-face probability margin")
        raw_n = L*Haxes.T*hessian(lambda *v:N(mat2(v),B),d)*Haxes
        raw_f = L*frame_f[:,:3].T*ext_hess*frame_f[:,:3]
        def boundary_values(raw, kappa, peak, points):
            curvature = raw/kappa**2
            spill = abs(curvature[0,0])*X**2/2 + X*Y*sum(abs(curvature[0,j]) for j in (1,2))
            tan = np.array(curvature[1:,1:].tolist(),dtype=float)
            at_vertex = float(peak-spill)-np.einsum("...i,ij,...j->...", points, tan, points)/2
            return np.minimum.reduce([at_vertex[:-1,:-1], at_vertex[1:,:-1],
                                      at_vertex[:-1,1:],at_vertex[1:,1:]])
        mesh = np.linspace(-Y,Y,cells+1)
        slope = float(t)
        total = 0.
        for start in range(0,cells,64):
            sliver = mesh[start:min(cells,start+64)+1]
            points = np.stack(np.meshgrid(sliver,mesh,indexing="ij"),axis=-1)
            pn = boundary_values(raw_n,kn,log_nom,points)
            pf = boundary_values(raw_f,kf,log_alt,points)
            crossing = np.clip((pn-pf)/(1+slope),-X,X)
            # Exact normal integral in each tangent cell.
            integral = (np.exp(pf-slope*X)*np.expm1(slope*(crossing+X))/slope
                        +np.exp(pn-crossing)*(-np.expm1(crossing-X)))
            total += np.sum(integral)
        log_fail = np.log(total*(2*Y/cells)**2)
    mixed = p*ki*unpack_full(full_i)+(1-p)*kf*unpack_full(full_f)
    height = mixed[0,0]-(mixed[0,1:]*(mixed[1:,1:]**-1)*mixed[1:,0])[0] - gap
    return [label,L,z,B,b_i,b,p,*list(ai),height,log_fail]


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--levels",type=int,nargs="+",default=[10**8,10**10,10**12])
    args.add_argument("--z",type=float,nargs="+",default=[8])
    args.add_argument("--fine",action="store_true")
    args.add_argument("--tiny-prior",action="store_true")
    args.add_argument("--cells",type=int,default=192)
    args.add_argument("--digits",type=int,default=45)
    opt=args.parse_args()
    print("i,L,z,B,b_true,b_comp,p,x_true,cross_1,cross_2,height,log_Bayes_lower_over_delta")
    for label in [1,2]:
        for L in opt.levels:
            for z in opt.z:
                row=one_case(label,L,z,opt.digits,opt.fine,opt.cells,opt.tiny_prior)
                print(",".join(mp.nstr(v,17) for v in row),flush=True)

"""Recompute the contact test using arbitrary precision and oblique tangent charts."""
import mpmath as mp


def calculate(label, digits, normal_index):
    mp.mp.dps = digits
    one = mp.mpf(1)
    covariance = mp.matrix([[41*one/40, 39*one/40], [39*one/40, 6*one/5]])
    precision = covariance**-1
    nominal = 2 - label
    other = 1 - nominal

    def matrix(coords):
        a, b, c = coords
        return mp.matrix([[a, b], [b, c]])

    def rate(coords, length, col):
        gram = matrix(coords)
        direction = precision[:, col]
        radial = (direction.T * gram * direction)[0]
        root = mp.sqrt(1 + 4*length*radial)
        central = ((precision * gram)[0, 0] + (precision * gram)[1, 1]
                   - 2 - mp.log(mp.det(gram)/mp.det(covariance)))/2
        angular = (root-1 + mp.log(2/(root+1)))/2
        return central + length*precision[col, col]/2 - angular

    def grad(coords, length, col):
        return mp.matrix([mp.diff(lambda *a: rate(a, length, col), tuple(coords),
                                  tuple(int(m == j) for m in range(3))) for j in range(3)])

    def profile(coords):
        unit = precision[:, other]
        return ((unit.T * matrix(coords) * unit)[0] - precision[other, other])/precision[other, other]**2

    def system(a, b, c, length, multiplier):
        coords = (a, b, c)
        alt = profile(coords)
        residual = grad(coords, alt, other) + multiplier*grad(coords, length, nominal)
        return (rate(coords, length, nominal)-1, rate(coords, alt, other)-1, *residual)

    seed = (2.708, -.962, 3.759, 9.918, 1.) if label == 1 else (3.211, -.962, 3.170, 8.472, 1.)
    solution = mp.findroot(system, seed)
    coords = tuple(solution[:3])
    length, tilt = solution[3:5]
    alt = profile(coords)
    n = grad(coords, length, nominal)
    free = [j for j in range(3) if j != normal_index]
    tangent = mp.matrix(3, 2)
    for j, coord in enumerate(free):
        tangent[coord, j] = 1
        tangent[normal_index, j] = -n[coord]/n[normal_index]

    def curvature(bias, col):
        def restricted(y1, y2, b):
            h = mp.matrix(coords) + tangent*mp.matrix([y1, y2])
            return rate(h, b, col)
        zero = (0, 0, bias)
        return mp.matrix([[mp.diff(restricted, zero, tuple(int(m == j)+int(m == k) for m in range(3)))
                           for k in range(3)] for j in range(3)])

    A = curvature(length, nominal)[:2, :2]
    full = curvature(alt, other)
    Q, h, k = full[:2, :2], full[:2, 2], full[2, 2]
    R = (Q + tilt*A)/(1+tilt)
    r = (h.T * R**-1 * h)[0]
    lam = max(mp.mpf(0), (1+tilt)/tilt * (1/k - 1/r))

    def prefactor(bias, col):
        unit = precision[:, col]
        radial = (unit.T * matrix(coords) * unit)[0]
        angular = 2*mp.sqrt(bias*radial)/(1+mp.sqrt(1+4*bias*radial))
        return 1/(2*(2*mp.pi)**mp.mpf('1.5') * mp.det(matrix(coords))**mp.mpf('1.5')
                  * abs(n[normal_index]) * mp.sqrt(1-angular**4))

    mass1 = 2*mp.pi*prefactor(length, nominal)/mp.sqrt(mp.det(R-lam*h*h.T/(1+tilt)))
    mass2 = 2*mp.pi*prefactor(alt, other)/(tilt*mp.sqrt(mp.det(R+tilt*lam*h*h.T/(1+tilt))))
    c = mp.log(mass1/mass2)/(1+tilt)
    test_constant = mass1*mp.exp(-c)
    rho_prime = tilt/(1+tilt)*mp.diff(lambda b: rate(coords, b, nominal), length)
    # The competing slice is a singleton at contact. The nominal support
    # problem in its three remaining Gram entries admits a scalar multiplier.
    H = matrix(coords)
    inv_h = H**-1
    s = mp.mpf(191)/2235
    alpha = [mp.mpf(1320)/2235, mp.mpf(790)/2235]
    gls_cov = mp.diag([s, 1, 1])
    gls_cov[1:,1:] = covariance
    inv_gls = gls_cov**-1
    direction = mp.matrix([alpha[nominal], int(nominal==0), int(nominal==1)])
    score = inv_gls*direction
    hh = (direction.T*score)[0]
    comp_score = precision[:,other]
    scale = 2*alt/(1+mp.sqrt(1+4*alt*(comp_score.T*H*comp_score)[0]))
    zcomp = alpha[other]*scale*H*comp_score
    xcomp = s + alpha[other]**2*alt

    def slice_cost(x, u, v):
        full = mp.matrix([[x,u,v],[u,H[0,0],H[0,1]],[v,H[1,0],H[1,1]]])
        axial = (score.T*full*score)[0]/hh
        product = full*inv_gls
        return (sum(product[j,j] for j in range(3))-3-mp.log(mp.det(product))
                -(axial-1-mp.log(axial)))/2

    def mix_eq(x,u,v,p,mult):
        ztrue = mp.matrix([u,v])
        z = p*ztrue+(1-p)*zcomp
        dz = -2*inv_h*z
        point = (x,u,v)
        grad = mp.matrix([mp.diff(slice_cost,point,tuple(int(j==k) for j in range(3))) for k in range(3)])
        support = mp.matrix([1, dz[0], dz[1]])-mult*grad
        return (*support, slice_cost(*point)-1, x-xcomp+(dz.T*(ztrue-zcomp))[0])

    seed_mix = (1.59,-1.51,1.97,.5,.32) if label==1 else (3.34,2.69,-2.4,.5,.32)
    x,u,v,p,mult = mp.findroot(mix_eq, seed_mix)
    assert 0 < p < 1 and mult > 0
    witness = mp.matrix([[x,u,v],[u,H[0,0],H[0,1]],[v,H[1,0],H[1,1]]])
    assert mp.det(witness)>0 and (score.T*witness*score)[0]>hh
    z = p*mp.matrix([u,v])+(1-p)*zcomp
    mixed_height = p*x+(1-p)*xcomp-(z.T*inv_h*z)[0]
    return dict(B=length, alt=alt, tilt=tilt, beta=1/(2*rho_prime), ratio=r/k, M=mixed_height, p_true=p,
                variance=lam/(1-k*lam), coefficient=test_constant, z_critical=-mp.log(test_constant))


if __name__ == "__main__":
    for label in (1, 2):
        first = calculate(label, 38, 0)
        second = calculate(label, 70, 2)
        print("label", label)
        for field in first:
            print(field, mp.nstr(second[field], 25))
            assert abs(first[field]-second[field]) < mp.mpf("1e-34")

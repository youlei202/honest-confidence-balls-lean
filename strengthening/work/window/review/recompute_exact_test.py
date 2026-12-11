"""Independent high-precision recomputation of the exact conditional test of ../independent_derivation.md (Section 4)
at the critical threshold z = z_c with q = 1 and d = L in {50, 100, 200}.

Uses 4 worker processes and 38-decimal-digit
mpmath arithmetic (avoiding IEEE binary64 underflow of exp(-200) ~ 1.38e-87).
Cross-checks two resolutions of the exact (R, T) Bessel integral at L = 50, 100, 200,
plus the independent (Z_0, Q_0) conditional noncentral-chi-square expectation at L = 50, 100.
"""

import multiprocessing as mproc
import mpmath as mp


def gauss_legendre(n, dps=38):
    mp.mp.dps = dps
    xs, ws = [], []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        z = mp.cos(mp.pi * (i - mp.mpf('0.25')) / (n + mp.mpf('0.5')))
        for _ in range(30):
            p1, p2 = mp.mpf(1), mp.mpf(0)
            for j in range(1, n + 1):
                p3, p2 = p2, p1
                p1 = ((2 * j - 1) * z * p2 - (j - 1) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1)
            dz = -p1 / pp
            z += dz
            if abs(dz) < mp.mpf(10) ** (-dps + 3):
                break
        w = 2 / ((1 - z * z) * pp * pp)
        xs.append(-z)
        ws.append(w)
        if i != n + 1 - i:
            xs.append(z)
            ws.append(w)
    pairs = sorted(zip(xs, ws), key=lambda pr: pr[0])
    return [mp.nstr(p[0], dps) for p in pairs], [mp.nstr(p[1], dps) for p in pairs]


def ncx2_sf(df, nc, x):
    """Exact survival probability P(chi^2_df(nc) >= x) via strictly positive Poisson-Gamma sum
    using exact upward recurrence Q(a+1, z) = Q(a, z) + z^a e^{-z} / Gamma(a+1)."""
    if x <= 0:
        return mp.mpf(1)
    half_nc = nc / 2
    half_x = x / 2
    half_df = mp.mpf(df) / 2
    center_lo = min(half_nc, max(mp.mpf(0), half_x - half_df))
    center_hi = max(half_nc, half_x)
    sigma_lo = int(mp.ceil(mp.sqrt(half_nc + 10)))
    sigma_hi = int(mp.ceil(mp.sqrt(center_hi + 10)))
    k_min = max(0, int(mp.floor(center_lo)) - max(50, 16 * sigma_lo))
    k_max = int(mp.ceil(center_hi)) + max(80, 18 * sigma_hi)

    a = half_df + k_min
    q_val = mp.gammainc(a, half_x, mp.inf, regularized=True)
    log_g_term = a * mp.log(half_x) - half_x - mp.loggamma(a + 1)
    log_w = -half_nc + (k_min * mp.log(half_nc) - mp.loggamma(k_min + 1) if k_min > 0 else mp.mpf(0))

    total = mp.exp(log_w) * q_val
    tol = mp.mpf(10) ** (-mp.mp.dps - 2)
    for k in range(k_min + 1, k_max + 1):
        q_val += mp.exp(log_g_term)
        a_next = half_df + k
        log_g_term += mp.log(half_x / a_next)
        log_w += mp.log(half_nc / k)
        term = mp.exp(log_w) * q_val
        total += term
        if k > center_hi + 20 and term <= total * tol:
            break
    return total


def ncx2_cdf(df, nc, x):
    """Exact CDF P(chi^2_df(nc) <= x) via strictly positive Poisson-lower-Gamma sum
    using exact downward recurrence P(a-1, z) = P(a, z) + z^{a-1} e^{-z} / Gamma(a)."""
    if x <= 0:
        return mp.mpf(0)
    half_nc = nc / 2
    half_x = x / 2
    half_df = mp.mpf(df) / 2
    center_lo = min(half_nc, max(mp.mpf(0), half_x - half_df))
    center_hi = max(half_nc, half_x)
    sigma_lo = int(mp.ceil(mp.sqrt(half_nc + 10)))
    sigma_hi = int(mp.ceil(mp.sqrt(center_hi + 10)))
    k_min = max(0, int(mp.floor(center_lo)) - max(60, 16 * sigma_lo))
    k_max = int(mp.ceil(center_hi)) + max(80, 18 * sigma_hi)

    a = half_df + k_max
    p_val = mp.gammainc(a, 0, half_x, regularized=True)
    log_g_term = (a - 1) * mp.log(half_x) - half_x - mp.loggamma(a)
    log_w = -half_nc + (k_max * mp.log(half_nc) - mp.loggamma(k_max + 1) if k_max > 0 else mp.mpf(0))

    total = mp.exp(log_w) * p_val
    for k in range(k_max - 1, k_min - 1, -1):
        p_val += mp.exp(log_g_term)
        a_curr = half_df + k
        if a_curr > 0:
            log_g_term += mp.log(a_curr / half_x)
        log_w += mp.log((k + 1) / half_nc)
        total += mp.exp(log_w) * p_val
    return total


def ncx2_pdf(df, nc, x):
    nu = mp.mpf(df) / 2 - 1
    z = mp.sqrt(nc * x)
    return mp.mpf('0.5') * mp.exp(-(x + nc) / 2) * ((x / nc) ** (nu / 2)) * mp.besseli(nu, z)


def ncx2_isf_exp_minus_L(df, nc, L_val):
    target_log = -mp.mpf(L_val)
    d_mp = mp.mpf(df)

    def cgf_rate(th):
        y = 1 - 2 * th
        x_th = d_mp / y + nc / (y * y)
        return th * x_th + (d_mp / 2) * mp.log(y) - nc * th / y - L_val

    lo, hi = mp.mpf(0), mp.mpf('0.499999')
    for _ in range(55):
        mid = (lo + hi) / 2
        if cgf_rate(mid) < 0:
            lo = mid
        else:
            hi = mid
    th0 = (lo + hi) / 2
    y0 = 1 - 2 * th0
    x = d_mp / y0 + nc / (y0 * y0)

    for _ in range(20):
        sf = ncx2_sf(df, nc, x)
        f_err = mp.log(sf) - target_log
        if abs(f_err) < mp.mpf(10) ** (-mp.mp.dps + 6):
            break
        pdf = ncx2_pdf(df, nc, x)
        x_new = x + f_err * (sf / pdf)
        x = x_new if x_new > 0 else x / 2
    return x


def _rt_worker(args):
    dps, L_val, R_str, jac_R_str, beta_str, gamma_str, xs_T_str, ws_T_str = args
    mp.mp.dps = dps
    R = mp.mpf(R_str)
    jac_R = mp.mpf(jac_R_str)
    beta_L = mp.mpf(beta_str)
    gamma = mp.mpf(gamma_str)
    xs_T = [mp.mpf(s) for s in xs_T_str]
    ws_T = [mp.mpf(s) for s in ws_T_str]

    d = L_val
    nu_b = mp.mpf(d) / 2 - 1
    nc_comp = L_val * gamma * R
    x_crit = ncx2_isf_exp_minus_L(d, nc_comp, L_val)
    T_hi = x_crit / L_val

    T_split1 = max(mp.mpf('0.2'), T_hi - mp.mpf('6.0') / (mp.mpf('0.06') * L_val))
    T_split2 = max(mp.mpf('0.2'), T_hi - mp.mpf('20.0') / (mp.mpf('0.06') * L_val))
    T_min = max(mp.mpf('0.1'), T_hi - mp.mpf('50.0') / (mp.mpf('0.06') * L_val))

    const_part = (
        mp.mpf(L_val)
        + 2 * mp.log(L_val) - mp.log(4)
        + (nu_b / 2) * mp.log(R / (beta_L * gamma))
        - mp.mpf('0.5') * L_val * (1 + gamma) * (R + beta_L)
    )
    c_z1 = L_val * mp.sqrt(gamma * R)
    c_z2 = L_val * mp.sqrt(beta_L)

    sub_T = mp.mpf(0)
    for a_t, b_t in ((T_min, T_split2), (T_split2, T_split1), (T_split1, T_hi)):
        if b_t <= a_t:
            continue
        mid_t = (a_t + b_t) / 2
        half_t = (b_t - a_t) / 2
        for x_t, w_t in zip(xs_T, ws_T):
            T = mid_t + half_t * x_t
            sqT = mp.sqrt(T)
            log_val = (
                const_part
                - mp.mpf('0.5') * L_val * T
                + mp.log(mp.besseli(nu_b, c_z1 * sqT))
                + mp.log(mp.besseli(nu_b, c_z2 * sqT))
            )
            sub_T += half_t * w_t * mp.exp(log_val)

    return mp.nstr(jac_R * sub_T, dps)


def _zq_worker(args):
    dps, L_val, z0_str, wz_jac_str, beta_str, lam_str, Q_lo_str, Q_hi_str, xs_Q_str, ws_Q_str = args
    mp.mp.dps = dps
    z0 = mp.mpf(z0_str)
    wz_jac = mp.mpf(wz_jac_str)
    beta_L = mp.mpf(beta_str)
    lam_std = mp.mpf(lam_str)
    Q_lo = mp.mpf(Q_lo_str)
    Q_hi = mp.mpf(Q_hi_str)
    xs_Q = [mp.mpf(s) for s in xs_Q_str]
    ws_Q = [mp.mpf(s) for s in ws_Q_str]

    d = L_val
    m = mp.sqrt(beta_L)
    gamma = lam_std * lam_std
    k_half = mp.mpf(d - 1) / 2
    log_norm_Z = -mp.mpf('0.5') * mp.log(2 * mp.pi)
    log_norm_Q = -k_half * mp.log(2) - mp.loggamma(k_half)
    log_pz = log_norm_Z - z0 * z0 / 2
    w1 = lam_std * m + z0 / mp.sqrt(L_val)

    mid_Q, half_Q = (Q_lo + Q_hi) / 2, (Q_hi - Q_lo) / 2
    sub = mp.mpf(0)
    for xq, wq in zip(xs_Q, ws_Q):
        q0 = mid_Q + half_Q * xq
        log_pq = log_norm_Q + (k_half - 1) * mp.log(q0) - q0 / 2
        nu = L_val * gamma * (w1 * w1 + q0 / L_val)
        eta = L_val * ((m + lam_std * w1) ** 2) + gamma * q0
        x_crit = ncx2_isf_exp_minus_L(d, nu, L_val)
        cdf_val = ncx2_cdf(d, eta, x_crit)
        if cdf_val > 0:
            sub += (half_Q * wq) * mp.exp(mp.mpf(L_val) + log_pz + log_pq + mp.log(cdf_val))
    return mp.nstr(wz_jac * sub, dps)


def compute_zc_and_contact():
    mp.mp.dps = 65
    Gamma = mp.matrix([
        [mp.mpf(1), mp.mpf(1)/20, mp.mpf(0)],
        [mp.mpf(1)/20, mp.mpf(1)/8, mp.mpf(1)/40],
        [mp.mpf(0), mp.mpf(1)/40, mp.mpf(1)/5],
    ])
    D = mp.matrix([
        [mp.mpf(-1), mp.mpf(-1)],
        [mp.mpf(1), mp.mpf(0)],
        [mp.mpf(0), mp.mpf(1)],
    ])
    C = D.T * Gamma * D
    det_C = C[0, 0] * C[1, 1] - C[0, 1] ** 2
    gamma = (C[0, 1] ** 2) / det_C
    C_inv = C ** -1

    u_f = mp.matrix([C_inv[0, 1], C_inv[1, 1]])
    h_f = C_inv[1, 1]
    d_zf = mp.matrix([u_f[0] ** 2, 2 * u_f[0] * u_f[1], u_f[1] ** 2])

    u_i = mp.matrix([C_inv[0, 0], C_inv[1, 0]])
    h_i = C_inv[0, 0]
    d_zi = mp.matrix([u_i[0] ** 2, 2 * u_i[0] * u_i[1], u_i[1] ** 2])

    def A1(x):
        q = mp.sqrt(1 + 4 * x * x)
        return (q - 1) / 2 + mp.log(2 / (1 + q)) / 2

    def phi1(y):
        return (y - 1 - mp.log(y)) / 2

    def W_C(H11, H12, H22):
        det_H = H11 * H22 - H12 * H12
        tr = C_inv[0, 0] * H11 + 2 * C_inv[0, 1] * H12 + C_inv[1, 1] * H22
        return (tr - 2 - mp.log(det_H / det_C)) / 2

    def grad_W_C(H11, H12, H22):
        det_H = H11 * H22 - H12 * H12
        return mp.matrix([
            (C_inv[0, 0] - H22 / det_H) / 2,
            C_inv[0, 1] + H12 / det_H,
            (C_inv[1, 1] - H11 / det_H) / 2,
        ])

    def N0(v3, B):
        zf = d_zf[0] * v3[0] + d_zf[1] * v3[1] + d_zf[2] * v3[2]
        return W_C(v3[0], v3[1], v3[2]) + B * h_f / 2 - A1(mp.sqrt(B * zf))

    def grad_N0(v3, B):
        zf = d_zf[0] * v3[0] + d_zf[1] * v3[1] + d_zf[2] * v3[2]
        q = mp.sqrt(1 + 4 * B * zf)
        return grad_W_C(v3[0], v3[1], v3[2]) - (B / (1 + q)) * d_zf

    def J1(v3):
        zi = d_zi[0] * v3[0] + d_zi[1] * v3[1] + d_zi[2] * v3[2]
        return W_C(v3[0], v3[1], v3[2]) - phi1(zi / h_i)

    def grad_J1(v3):
        zi = d_zi[0] * v3[0] + d_zi[1] * v3[1] + d_zi[2] * v3[2]
        return grad_W_C(v3[0], v3[1], v3[2]) - ((1 - h_i / zi) / (2 * h_i)) * d_zi

    x_vec = mp.matrix([mp.mpf('8.0'), mp.mpf('7.0'), mp.mpf('15.0'), mp.mpf('9.9'), mp.mpf('1.0')])

    def F_contact(v):
        v3 = mp.matrix([v[0], v[1], v[2]])
        gn0 = grad_N0(v3, v[3])
        gj1 = grad_J1(v3)
        return mp.matrix([N0(v3, v[3]) - 1, J1(v3) - 1, gj1[0] + v[4] * gn0[0], gj1[1] + v[4] * gn0[1], gj1[2] + v[4] * gn0[2]])

    for _ in range(50):
        fv = F_contact(x_vec)
        if mp.norm(fv) < mp.mpf('1e-58'):
            break
        Jmat = mp.matrix(5, 5)
        eps = mp.mpf('1e-30')
        for c in range(5):
            xp, xm = x_vec.copy(), x_vec.copy()
            xp[c] += eps
            xm[c] -= eps
            df = (F_contact(xp) - F_contact(xm)) / (2 * eps)
            for r in range(5):
                Jmat[r, c] = df[r]
        step = mp.lu_solve(Jmat, -fv)
        alpha = mp.mpf(1)
        while alpha > mp.mpf('1e-10'):
            cand = x_vec + alpha * step
            if cand[0] * cand[2] - cand[1] ** 2 > 0 and cand[0] > 0 and cand[3] > 0 and cand[4] > 0:
                if mp.norm(F_contact(cand)) < mp.norm(fv):
                    break
            alpha /= 2
        x_vec = x_vec + alpha * step

    H_vec = mp.matrix([x_vec[0], x_vec[1], x_vec[2]])
    B_star, t_star = x_vec[3], x_vec[4]
    zi_star = d_zi[0] * H_vec[0] + d_zi[1] * H_vec[1] + d_zi[2] * H_vec[2]
    zf_star = d_zf[0] * H_vec[0] + d_zf[1] * H_vec[1] + d_zf[2] * H_vec[2]
    b0_star = (zi_star - h_i) / (h_i ** 2)

    n_vec = grad_N0(H_vec, B_star)
    n_norm = mp.norm(n_vec)
    e_n = n_vec / n_norm
    tmp = mp.matrix([mp.mpf(1), mp.mpf(0), mp.mpf(0)])
    u1 = tmp - (tmp.T * e_n)[0] * e_n
    u1 = u1 / mp.norm(u1)
    u2 = mp.matrix([e_n[1] * u1[2] - e_n[2] * u1[1], e_n[2] * u1[0] - e_n[0] * u1[2], e_n[0] * u1[1] - e_n[1] * u1[0]])
    E = mp.matrix([[u1[0], u2[0]], [u1[1], u2[1]], [u1[2], u2[2]]])

    eps2 = mp.mpf('1e-18')
    H_N0, H_N1 = mp.matrix(3, 3), mp.matrix(3, 3)

    def grad_H_N1(v3, b):
        zi = d_zi[0] * v3[0] + d_zi[1] * v3[1] + d_zi[2] * v3[2]
        q = mp.sqrt(1 + 4 * b * zi)
        return grad_W_C(v3[0], v3[1], v3[2]) - (b / (1 + q)) * d_zi

    for c in range(3):
        ep, em = H_vec.copy(), H_vec.copy()
        ep[c] += eps2
        em[c] -= eps2
        g0 = (grad_N0(ep, B_star) - grad_N0(em, B_star)) / (2 * eps2)
        g1 = (grad_H_N1(ep, b0_star) - grad_H_N1(em, b0_star)) / (2 * eps2)
        for r in range(3):
            H_N0[r, c] = g0[r]
            H_N1[r, c] = g1[r]
    N1_Hb = (grad_H_N1(H_vec, b0_star + eps2) - grad_H_N1(H_vec, b0_star - eps2)) / (2 * eps2)
    q_comp = mp.sqrt(1 + 4 * b0_star * zi_star)
    k_val = 2 * (zi_star ** 2) / (q_comp * ((1 + q_comp) ** 2))

    A_mat = E.T * H_N0 * E
    Q_mat = E.T * H_N1 * E
    h_vec = E.T * N1_Hb
    R_mat = (Q_mat + t_star * A_mat) / (1 + t_star)
    r_val = (h_vec.T * (R_mat ** -1) * h_vec)[0]
    lam_val = (1 + 1 / t_star) * (1 / k_val - 1 / r_val)
    U_mat = R_mat - (lam_val / (1 + t_star)) * (h_vec * h_vec.T)
    V_mat = R_mat + (t_star * lam_val / (1 + t_star)) * (h_vec * h_vec.T)

    det_U = U_mat[0, 0] * U_mat[1, 1] - U_mat[0, 1] * U_mat[1, 0]
    det_V = V_mat[0, 0] * V_mat[1, 1] - V_mat[0, 1] * V_mat[1, 0]
    det_H = H_vec[0] * H_vec[2] - H_vec[1] ** 2

    th0 = 2 * mp.sqrt(B_star * zf_star) / (1 + mp.sqrt(1 + 4 * B_star * zf_star))
    th1 = 2 * mp.sqrt(b0_star * zi_star) / (1 + mp.sqrt(1 + 4 * b0_star * zi_star))
    d0 = mp.mpf(1) / (2 * ((2 * mp.pi) ** mp.mpf('1.5')) * (det_H ** mp.mpf('1.5')) * n_norm * mp.sqrt(1 - th0 ** 4))
    d1 = mp.mpf(1) / (2 * ((2 * mp.pi) ** mp.mpf('1.5')) * (det_H ** mp.mpf('1.5')) * n_norm * mp.sqrt(1 - th1 ** 4))
    a_c = 2 * mp.pi * d0 / mp.sqrt(det_U)
    b_c = 2 * mp.pi * d1 / (t_star * mp.sqrt(det_V))
    C_star = (a_c ** (t_star / (1 + t_star))) * (b_c ** (1 / (1 + t_star)))
    z_c = -mp.log(C_star)

    def solve_moving_B(L_val, z_target):
        mp.mp.dps = 65
        rho_target = mp.mpf(1) - (z_target + mp.log(L_val) / 2) / L_val
        xv = x_vec.copy()

        def Fm(v):
            v3 = mp.matrix([v[0], v[1], v[2]])
            gn0 = grad_N0(v3, v[3])
            gj1 = grad_J1(v3)
            return mp.matrix([N0(v3, v[3]) - rho_target, J1(v3) - rho_target, gj1[0] + v[4] * gn0[0], gj1[1] + v[4] * gn0[1], gj1[2] + v[4] * gn0[2]])

        for _ in range(40):
            fv = Fm(xv)
            if mp.norm(fv) < mp.mpf('1e-55'):
                break
            Jm = mp.matrix(5, 5)
            for c in range(5):
                xp, xm = xv.copy(), xv.copy()
                xp[c] += mp.mpf('1e-28')
                xm[c] -= mp.mpf('1e-28')
                df = (Fm(xp) - Fm(xm)) / mp.mpf('2e-28')
                for r in range(5):
                    Jm[r, c] = df[r]
            xv = xv + mp.lu_solve(Jm, -fv)
        C_ff, C_ii, C_if = C[1, 1], C[0, 0], C[0, 1]
        s_c = C_ii - (C_if ** 2) / C_ff
        lam_std = -C_if / mp.sqrt(det_C)
        H_B = mp.matrix([[xv[0], xv[1]], [xv[1], xv[2]]])
        w_vec = mp.matrix([1 / mp.sqrt(s_c), -(C_if / C_ff) / mp.sqrt(s_c)])
        R_B = (w_vec.T * H_B * w_vec)[0]
        beta_L = xv[3] / C_ff
        return xv[3], beta_L, R_B, lam_std, gamma

    return z_c, C_star, solve_moving_B


def run_RT_parallel(pool, L_val, beta_L, R_B, gamma, n_R=48, n_T=32, half_sigmas_R=9.0, dps=35):
    mp.mp.dps = dps
    xs_R, ws_R = gauss_legendre(n_R, dps=dps)
    xs_T, ws_T = gauss_legendre(n_T, dps=dps)
    sigma_R = mp.sqrt(mp.mpf('115.0') / L_val)
    R_lo = max(mp.mpf('1.2'), R_B - half_sigmas_R * sigma_R)
    R_hi = R_B + half_sigmas_R * sigma_R
    mid_R, half_R = (R_lo + R_hi) / 2, (R_hi - R_lo) / 2

    tasks = []
    for x_r_s, w_r_s in zip(xs_R, ws_R):
        R = mid_R + half_R * mp.mpf(x_r_s)
        jac_R = half_R * mp.mpf(w_r_s)
        tasks.append((dps, L_val, mp.nstr(R, dps), mp.nstr(jac_R, dps), mp.nstr(beta_L, dps), mp.nstr(gamma, dps), xs_T, ws_T))

    parts = pool.map(_rt_worker, tasks)
    mp.mp.dps = dps
    return sum((mp.mpf(p) for p in parts), mp.mpf(0))


def run_ZQ_parallel(pool, L_val, beta_L, lam_std, n_Z=28, n_Q=28, dps=30):
    mp.mp.dps = dps
    xs_Z, ws_Z = gauss_legendre(n_Z, dps=dps)
    xs_Q, ws_Q = gauss_legendre(n_Q, dps=dps)
    Z_lo, Z_hi = mp.mpf('-8.0'), mp.mpf('8.0')
    mid_Z, half_Z = (Z_lo + Z_hi) / 2, (Z_hi - Z_lo) / 2

    sigma_Q = mp.sqrt(2 * mp.mpf(L_val - 1))
    Q_lo = max(mp.mpf('0.3'), mp.mpf(L_val - 1) - mp.mpf('7.5') * sigma_Q)
    Q_hi = mp.mpf(L_val - 1) + mp.mpf('9.0') * sigma_Q

    tasks = []
    for xz_s, wz_s in zip(xs_Z, ws_Z):
        z0 = mid_Z + half_Z * mp.mpf(xz_s)
        wz_jac = half_Z * mp.mpf(wz_s)
        tasks.append((dps, L_val, mp.nstr(z0, dps), mp.nstr(wz_jac, dps), mp.nstr(beta_L, dps), mp.nstr(lam_std, dps), mp.nstr(Q_lo, dps), mp.nstr(Q_hi, dps), xs_Q, ws_Q))

    parts = pool.map(_zq_worker, tasks)
    mp.mp.dps = dps
    return sum((mp.mpf(p) for p in parts), mp.mpf(0))


if __name__ == '__main__':
    z_c, C_star, solve_moving_B = compute_zc_and_contact()
    print("C_* =", mp.nstr(C_star, 30), flush=True)
    print("z_c =", mp.nstr(z_c, 30), flush=True)

    with mproc.Pool(processes=4) as pool:
        for L_val in (50, 100, 200):
            B_L, beta_L, R_B, lam_std, gamma = solve_moving_B(L_val, z_c)
            r_med = run_RT_parallel(pool, L_val, beta_L, R_B, gamma, n_R=40, n_T=28, half_sigmas_R=8.5, dps=35)
            r_fine = run_RT_parallel(pool, L_val, beta_L, R_B, gamma, n_R=60, n_T=40, half_sigmas_R=10.5, dps=35)
            print(f"\n=== L = d = {L_val} ===", flush=True)
            print("B_{1,L}          =", mp.nstr(B_L, 20), flush=True)
            print("Method A (40x28) =", mp.nstr(r_med, 16), flush=True)
            print("Method A (60x40) =", mp.nstr(r_fine, 16), flush=True)
            print("|fine - med|     =", mp.nstr(abs(r_fine - r_med), 4), flush=True)
            if L_val in (50, 100):
                r_zq = run_ZQ_parallel(pool, L_val, beta_L, lam_std, n_Z=28, n_Q=28, dps=30)
                print("Method B (Z0,Q0) =", mp.nstr(r_zq, 16), flush=True)
                print("|MethA - MethB|  =", mp.nstr(abs(r_fine - r_zq), 4), flush=True)

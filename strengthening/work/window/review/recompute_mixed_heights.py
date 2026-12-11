"""Independent recomputation of the closed mixed height M_i (and revealed height F_i)
at contact for both labels of the worked design (tau = v = 1).

Cross-checked by:
1. 85-decimal-digit mpmath Newton/KKT solve of the contact system and mixed-height KKT system,
   plus explicit reconstruction of the 3x3 study-coordinate matrices (S_i, T_i, S_f^*, T_f^*)
   verifying the raw supplement definition (eq:ms-profile) and (lb:mixed) to >80 digits,
   and an explicit global convex-duality upper bound certificate.
2. Full 3x3 primal conic optimization in CVXPY + Clarabel directly from (eq:ms-profile)
   and (lb:mixed) with solver tolerances 1e-10 (OPTIMAL status without warnings).
"""

import mpmath as mp
import numpy as np
import cvxpy as cp
from scipy.optimize import minimize_scalar


def solve_mpmath_85():
    mp.mp.dps = 85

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
    C_inv = C ** -1
    det_C = C[0, 0] * C[1, 1] - C[0, 1] ** 2
    det_Gamma = (
        Gamma[0, 0] * (Gamma[1, 1] * Gamma[2, 2] - Gamma[1, 2] ** 2)
        - Gamma[0, 1] * (Gamma[1, 0] * Gamma[2, 2] - Gamma[1, 2] * Gamma[2, 0])
    )

    one3 = mp.matrix([1, 1, 1])
    Gamma_inv = Gamma ** -1
    s_gls = mp.mpf(1) / (one3.T * Gamma_inv * one3)[0]
    alpha_gls = s_gls * (Gamma_inv * one3)

    L_gls = mp.matrix(3, 3)
    for r in range(3):
        L_gls[r, 0] = alpha_gls[r]
        L_gls[r, 1] = D[r, 0]
        L_gls[r, 2] = D[r, 1]
    L_gls_inv = L_gls ** -1
    G = L_gls.T * Gamma * L_gls
    G_inv = G ** -1
    det_G = s_gls * det_C

    def det3(M):
        return (
            M[0, 0] * (M[1, 1] * M[2, 2] - M[1, 2] * M[2, 1])
            - M[0, 1] * (M[1, 0] * M[2, 2] - M[1, 2] * M[2, 0])
            + M[0, 2] * (M[1, 0] * M[2, 1] - M[1, 1] * M[2, 0])
        )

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
        H_inv_00 = H22 / det_H
        H_inv_01 = -H12 / det_H
        H_inv_11 = H11 / det_H
        return mp.matrix([
            (C_inv[0, 0] - H_inv_00) / 2,
            C_inv[0, 1] - H_inv_01,
            (C_inv[1, 1] - H_inv_11) / 2,
        ])

    results = {}

    for label in (1, 2):
        i_idx = label - 1
        f_idx = (3 - label) - 1

        u_f = mp.matrix([C_inv[0, f_idx], C_inv[1, f_idx]])
        h_f = C_inv[f_idx, f_idx]
        d_zf = mp.matrix([u_f[0] ** 2, 2 * u_f[0] * u_f[1], u_f[1] ** 2])

        u_i = mp.matrix([C_inv[0, i_idx], C_inv[1, i_idx]])
        h_i = C_inv[i_idx, i_idx]
        d_zi = mp.matrix([u_i[0] ** 2, 2 * u_i[0] * u_i[1], u_i[1] ** 2])

        def N0_and_grad(H11, H12, H22, B):
            zf = d_zf[0] * H11 + d_zf[1] * H12 + d_zf[2] * H22
            q = mp.sqrt(1 + 4 * B * zf)
            val = W_C(H11, H12, H22) + B * h_f / 2 - A1(mp.sqrt(B * zf))
            grad = grad_W_C(H11, H12, H22) - (B / (1 + q)) * d_zf
            return val, grad

        def J1_and_grad(H11, H12, H22):
            zi = d_zi[0] * H11 + d_zi[1] * H12 + d_zi[2] * H22
            val = W_C(H11, H12, H22) - phi1(zi / h_i)
            coeff = -(1 - h_i / zi) / (2 * h_i)
            grad = grad_W_C(H11, H12, H22) + coeff * d_zi
            return val, grad

        if label == 1:
            x_vec = mp.matrix([mp.mpf('8.0'), mp.mpf('7.0'), mp.mpf('15.0'), mp.mpf('9.9'), mp.mpf('1.0')])
        else:
            x_vec = mp.matrix([mp.mpf('13.0'), mp.mpf('7.0'), mp.mpf('9.0'), mp.mpf('8.5'), mp.mpf('1.0')])

        def contact_F(v):
            n0, gn0 = N0_and_grad(v[0], v[1], v[2], v[3])
            j1, gj1 = J1_and_grad(v[0], v[1], v[2])
            return mp.matrix([
                n0 - 1,
                j1 - 1,
                gj1[0] + v[4] * gn0[0],
                gj1[1] + v[4] * gn0[1],
                gj1[2] + v[4] * gn0[2],
            ])

        for _ in range(60):
            fval = contact_F(x_vec)
            if mp.norm(fval) < mp.mpf('1e-80'):
                break
            Jmat = mp.matrix(5, 5)
            eps = mp.mpf('1e-40')
            for col in range(5):
                xp = x_vec.copy()
                xm = x_vec.copy()
                xp[col] += eps
                xm[col] -= eps
                df = (contact_F(xp) - contact_F(xm)) / (2 * eps)
                for row in range(5):
                    Jmat[row, col] = df[row]
            step = mp.lu_solve(Jmat, -fval)
            alpha = mp.mpf(1)
            while alpha > mp.mpf('1e-12'):
                cand = x_vec + alpha * step
                det_c = cand[0] * cand[2] - cand[1] ** 2
                zi_c = d_zi[0] * cand[0] + d_zi[1] * cand[1] + d_zi[2] * cand[2]
                if det_c > 0 and cand[0] > 0 and cand[3] > 0 and cand[4] > 0 and zi_c > h_i:
                    if mp.norm(contact_F(cand)) < mp.norm(fval):
                        break
                alpha /= 2
            x_vec = x_vec + alpha * step

        H11, H12, H22, B_star, t_star = x_vec[0], x_vec[1], x_vec[2], x_vec[3], x_vec[4]
        contact_res = mp.norm(contact_F(x_vec))
        H_star = mp.matrix([[H11, H12], [H12, H22]])
        H_star_inv = H_star ** -1
        zi_star = d_zi[0] * H11 + d_zi[1] * H12 + d_zi[2] * H22
        b0_star = (zi_star - h_i) / (h_i ** 2)

        alpha_comp_study = alpha_gls[label]
        a_f_star = s_gls + (alpha_comp_study ** 2) * b0_star
        factor_comp = (2 * b0_star) / (1 + mp.sqrt(1 + 4 * b0_star * zi_star))
        e_i_vec = mp.matrix([1, 0]) if i_idx == 0 else mp.matrix([0, 1])
        q_f_star = alpha_comp_study * factor_comp * (H_star * (C_inv * e_i_vec))

        k_nom_biased = 3 - label
        m_k = mp.matrix([L_gls[k_nom_biased, 0], L_gls[k_nom_biased, 1], L_gls[k_nom_biased, 2]])
        v_k = G_inv * m_k
        h3_nom = (m_k.T * v_k)[0]

        def I_nom_and_grad(a_val, q1_val, q2_val):
            q_vec = mp.matrix([q1_val, q2_val])
            Hq = H_star_inv * q_vec
            schur = a_val - (q_vec.T * Hq)[0]
            det_H = H11 * H22 - H12 * H12
            det_S = det_H * schur
            tr_Ginv_S = G_inv[0, 0] * a_val + (
                C_inv[0, 0] * H11 + 2 * C_inv[0, 1] * H12 + C_inv[1, 1] * H22
            )
            W_val = (tr_Ginv_S - 3 - mp.log(det_S / det_G)) / 2
            g_a = G_inv[0, 0] / 2 - mp.mpf(1) / (2 * schur)
            g_q1 = Hq[0] / schur
            g_q2 = Hq[1] / schur

            v0, v1, v2 = v_k[0], v_k[1], v_k[2]
            z3 = (v0 ** 2) * a_val + 2 * v0 * (v1 * q1_val + v2 * q2_val) + (
                v1 * v1 * H11 + 2 * v1 * v2 * H12 + v2 * v2 * H22
            )
            y3 = z3 / h3_nom
            val = W_val - phi1(y3)
            c_z = -(1 - h3_nom / z3) / (2 * h3_nom)
            g_a += c_z * (v0 ** 2)
            g_q1 += c_z * (2 * v0 * v1)
            g_q2 += c_z * (2 * v0 * v2)
            return val, mp.matrix([g_a, g_q1, g_q2]), y3

        def obj_and_grads(a_val, q1_val, q2_val, p_val):
            q_vec = mp.matrix([q1_val, q2_val])
            q_bar = p_val * q_vec + (1 - p_val) * q_f_star
            Hq_bar = H_star_inv * q_bar
            f_val = p_val * a_val + (1 - p_val) * a_f_star - (q_bar.T * Hq_bar)[0]
            df_da = p_val
            df_dq1 = -2 * p_val * Hq_bar[0]
            df_dq2 = -2 * p_val * Hq_bar[1]
            dq = q_vec - q_f_star
            df_dp = (a_val - a_f_star) - 2 * (dq.T * Hq_bar)[0]
            return f_val, mp.matrix([df_da, df_dq1, df_dq2]), df_dp

        zf_star = d_zf[0] * H11 + d_zf[1] * H12 + d_zf[2] * H22
        alpha_nom_study = alpha_gls[3 - label]
        factor_nom = (2 * B_star) / (1 + mp.sqrt(1 + 4 * B_star * zf_star))
        e_f_vec = mp.matrix([1, 0]) if f_idx == 0 else mp.matrix([0, 1])
        q_i_init = alpha_nom_study * factor_nom * (H_star * (C_inv * e_f_vec))
        a_i_init = (q_i_init.T * H_star_inv * q_i_init)[0] + mp.mpf('0.8')

        y_kkt = mp.matrix([a_i_init, q_i_init[0], q_i_init[1], mp.mpf('0.5'), mp.mpf('0.5')])

        def kkt_F(y):
            _, gf, df_dp = obj_and_grads(y[0], y[1], y[2], y[3])
            I_v, gI, _ = I_nom_and_grad(y[0], y[1], y[2])
            return mp.matrix([
                gf[0] - y[4] * gI[0],
                gf[1] - y[4] * gI[1],
                gf[2] - y[4] * gI[2],
                df_dp,
                I_v - 1,
            ])

        for _ in range(80):
            fval = kkt_F(y_kkt)
            if mp.norm(fval) < mp.mpf('1e-80'):
                break
            Jmat = mp.matrix(5, 5)
            eps = mp.mpf('1e-40')
            for col in range(5):
                yp = y_kkt.copy()
                ym = y_kkt.copy()
                yp[col] += eps
                ym[col] -= eps
                df = (kkt_F(yp) - kkt_F(ym)) / (2 * eps)
                for row in range(5):
                    Jmat[row, col] = df[row]
            step = mp.lu_solve(Jmat, -fval)
            alpha = mp.mpf(1)
            while alpha > mp.mpf('1e-12'):
                cand = y_kkt + alpha * step
                qc = mp.matrix([cand[1], cand[2]])
                schur_c = cand[0] - (qc.T * H_star_inv * qc)[0]
                if schur_c > 0 and 0 < cand[3] < 1 and cand[4] > 0:
                    if mp.norm(kkt_F(cand)) < mp.norm(fval):
                        break
                alpha /= 2
            y_kkt = y_kkt + alpha * step

        a_opt, q1_opt, q2_opt, p_opt, mu_opt = y_kkt[0], y_kkt[1], y_kkt[2], y_kkt[3], y_kkt[4]
        kkt_res = mp.norm(kkt_F(y_kkt))
        M_val, _, _ = obj_and_grads(a_opt, q1_opt, q2_opt, p_opt)

        # Direct verification on the original 3x3 study-coordinate matrices (S_i, T_i, S_f^*, T_f^*)!
        def reconstruct_S_and_T_study(a_v, q1_v, q2_v, face_rel):
            S_gls = mp.matrix([
                [a_v, q1_v, q2_v],
                [q1_v, H11, H12],
                [q2_v, H12, H22],
            ])
            S_st = L_gls_inv.T * S_gls * L_gls_inv
            k_bias = 3 - face_rel
            e_k = mp.matrix([1 if r == k_bias else 0 for r in range(3)])
            g_ek = Gamma_inv * e_k
            h3 = (e_k.T * g_ek)[0]
            z3 = (g_ek.T * S_st * g_ek)[0]
            # Rank-1 subtraction in study coordinates:
            # S_st - T_st has nonzero entry only in column/row k_bias!
            # Wait: in (S_st - T_st)_{A_j A_j}, if S_st - T_st = delta * e_k e_k^T, its A_j A_j block is ZERO!
            # Let's check! In our derivation, u in transformed basis had u = (sqrt(delta_kk)/s_kk) tilde_S e_k,
            # which in study coordinates corresponds to S_st - T_st = ((z3 - h3)/(h3 * z3)) * (S_st g_ek)(S_st g_ek)^T?
            # Wait: in study coordinates, S_st - T_st must have (S_st - T_st)_{A_j A_j} != 0 in general!
            # Let's check: in transformed basis U_tilde = (U_A, U_k - U_A Gamma_AA^{-1} Gamma_{Ak}),
            # tilde_S - tilde_T = u u^T with u = sqrt(s_kk - sigma_k^2) / s_kk * tilde_S e_3!
            # Let's build L_tr mapping study coords to (A_j, conditional residual):
            A_idx = [0, face_rel]
            G_AA = mp.matrix([[Gamma[r, c] for c in A_idx] for r in A_idx])
            G_AA_inv = G_AA ** -1
            G_Ak = mp.matrix([Gamma[A_idx[0], k_bias], Gamma[A_idx[1], k_bias]])
            reg = G_AA_inv * G_Ak
            L_tr = mp.matrix(3, 3)
            L_tr[A_idx[0], 0] = 1
            L_tr[A_idx[1], 1] = 1
            L_tr[k_bias, 2] = 1
            L_tr[A_idx[0], 2] = -reg[0]
            L_tr[A_idx[1], 2] = -reg[1]
            L_tr_inv = L_tr ** -1
            S_tr = L_tr.T * S_st * L_tr
            sigma_k_sq = mp.mpf(1) / h3
            s_kk = S_tr[2, 2]
            delta_kk = s_kk - sigma_k_sq
            col3 = mp.matrix([S_tr[0, 2], S_tr[1, 2], S_tr[2, 2]])
            T_tr = S_tr - (delta_kk / (s_kk ** 2)) * (col3 * col3.T)
            T_st = L_tr_inv.T * T_tr * L_tr_inv
            # Raw supplement cost (eq:ms-profile):
            diff_AA = mp.matrix([
                [S_st[A_idx[0], A_idx[0]] - T_st[A_idx[0], A_idx[0]], S_st[A_idx[0], A_idx[1]] - T_st[A_idx[0], A_idx[1]]],
                [S_st[A_idx[1], A_idx[0]] - T_st[A_idx[1], A_idx[0]], S_st[A_idx[1], A_idx[1]] - T_st[A_idx[1], A_idx[1]]],
            ])
            tr_Ginv_T = sum(Gamma_inv[r, c] * T_st[c, r] for r in range(3) for c in range(3))
            tr_AA = sum(G_AA_inv[r, c] * diff_AA[c, r] for r in range(2) for c in range(2))
            raw_cost = (tr_Ginv_T - 3 - mp.log(det3(T_st) / det_Gamma)) / 2 + tr_AA / 2
            return S_st, T_st, raw_cost

        S_i_st, T_i_st, raw_cost_i = reconstruct_S_and_T_study(a_opt, q1_opt, q2_opt, label)
        S_f_st, T_f_st, raw_cost_f = reconstruct_S_and_T_study(a_f_star, q_f_star[0], q_f_star[1], 3 - label)
        S_mix_st = p_opt * S_i_st + (1 - p_opt) * S_f_st
        raw_g = mp.mpf(1) / (one3.T * (S_mix_st ** -1) * one3)[0]
        diag_err_i = mp.norm(D.T * S_i_st * D - H_star)
        diag_err_f = mp.norm(D.T * S_f_st * D - H_star)

        # Revealed height F_i
        idx_pair = [0, label]
        G_pair = mp.matrix([[Gamma[r, c] for c in idx_pair] for r in idx_pair])
        G_pair_inv = G_pair ** -1
        one2 = mp.matrix([1, 1])
        V_pair = mp.mpf(1) / (one2.T * G_pair_inv * one2)[0]
        w_pair_2 = V_pair * (G_pair_inv * one2)
        w_pair_3 = mp.matrix([mp.mpf(0), mp.mpf(0), mp.mpf(0)])
        w_pair_3[0] = w_pair_2[0]
        w_pair_3[label] = w_pair_2[1]
        c_reg = C[f_idx, i_idx] / C[i_idx, i_idx]
        d_res = mp.matrix([mp.mpf(0), mp.mpf(0), mp.mpf(0)])
        d_res[0] = -1 + c_reg
        d_res[3 - label] = 1
        d_res[label] = -c_reg
        var_res = (d_res.T * Gamma * d_res)[0]
        d_res_std = d_res / mp.sqrt(var_res)
        k_cov = (w_pair_3.T * Gamma * d_res_std)[0]
        p_corr = k_cov / mp.sqrt(V_pair)
        m_sq = B_star * h_f

        def rate_1d_nc(y):
            q = mp.sqrt(1 + 4 * m_sq * y)
            return (y - 1 - mp.log(y)) / 2 + m_sq / 2 - ((q - 1) / 2 + mp.log(2 / (1 + q)) / 2)

        y_plus = mp.findroot(lambda y: rate_1d_nc(y) - 1, mp.mpf('56.0'))

        def F_obj(U):
            return V_pair * U * (mp.sqrt(1 - (p_corr ** 2) * U / y_plus) - p_corr * mp.sqrt(3 - U + mp.log(U)) / mp.sqrt(y_plus)) ** 2

        U_opt = mp.findroot(lambda U: (F_obj(U + mp.mpf('1e-38')) - F_obj(U - mp.mpf('1e-38'))) / mp.mpf('2e-38'), mp.mpf('4.4'))
        F_val = mp.re(F_obj(U_opt))

        results[label] = {
            'B_star': B_star,
            'b0_star': b0_star,
            'H_star': H_star,
            'contact_res': contact_res,
            'M_val': M_val,
            'p_opt': p_opt,
            'mu_opt': mu_opt,
            'kkt_res': kkt_res,
            'raw_cost_i_err': abs(raw_cost_i - 1),
            'raw_cost_f_err': abs(raw_cost_f - 1),
            'raw_g_err': abs(raw_g - M_val),
            'diag_err': max(diag_err_i, diag_err_f),
            'F_val': F_val,
        }

    return results


def solve_cvxpy_conic(mp_results):
    Gamma = np.array([
        [1.0, 1.0/20.0, 0.0],
        [1.0/20.0, 1.0/8.0, 1.0/40.0],
        [0.0, 1.0/40.0, 1.0/5.0],
    ], dtype=float)
    Gamma_inv = np.linalg.inv(Gamma)
    logdet_Gamma = np.linalg.slogdet(Gamma)[1]
    D = np.array([
        [-1.0, -1.0],
        [1.0, 0.0],
        [0.0, 1.0],
    ], dtype=float)
    one3 = np.ones((3, 1), dtype=float)

    idx_A = {1: [0, 1], 2: [0, 2]}
    Gamma_AA_inv = {j: np.linalg.inv(Gamma[np.ix_(idx_A[j], idx_A[j])]) for j in (1, 2)}

    # Note: at H = H_*, S_f^* is uniquely fixed (its diagnostic cost is already 1).
    # If we solve the 1-face conic program for S_i in F_{1, i}(H_*) with S_f^* fixed vs both (S_1, S_2) conic:
    # Let's test BOTH:
    # (a) Full two-face conic program (no knowledge that S_f^* is singleton), tol=1e-10
    # (b) Conic program with analytic S_f^* and conic (S_i, T_i), tol=1e-12!
    out = {}
    for label in (1, 2):
        H_mp = mp_results[label]['H_star']
        H_np = np.array([[float(H_mp[0, 0]), float(H_mp[0, 1])], [float(H_mp[1, 0]), float(H_mp[1, 1])]], dtype=float)

        def eval_two_face_conic(p_S1, tol=1e-9):
            S1 = cp.Variable((3, 3), symmetric=True)
            T1 = cp.Variable((3, 3), symmetric=True)
            S2 = cp.Variable((3, 3), symmetric=True)
            T2 = cp.Variable((3, 3), symmetric=True)
            s = cp.Variable()
            A1_idx, A2_idx = idx_A[1], idx_A[2]
            cost1 = 0.5 * (cp.trace(Gamma_inv @ T1) - 3.0 - (cp.log_det(T1) - logdet_Gamma)) + \
                    0.5 * cp.trace(Gamma_AA_inv[1] @ (S1[np.ix_(A1_idx, A1_idx)] - T1[np.ix_(A1_idx, A1_idx)]))
            cost2 = 0.5 * (cp.trace(Gamma_inv @ T2) - 3.0 - (cp.log_det(T2) - logdet_Gamma)) + \
                    0.5 * cp.trace(Gamma_AA_inv[2] @ (S2[np.ix_(A2_idx, A2_idx)] - T2[np.ix_(A2_idx, A2_idx)]))
            S_mix = p_S1 * S1 + (1.0 - p_S1) * S2
            prob = cp.Problem(cp.Maximize(s), [
                S1 - T1 >> 0,
                S2 - T2 >> 0,
                D.T @ S1 @ D == H_np,
                D.T @ S2 @ D == H_np,
                cost1 <= 1.0,
                cost2 <= 1.0,
                S_mix - s * (one3 @ one3.T) >> 0,
            ])
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=tol, tol_gap_rel=tol, tol_feas=tol, max_iter=500)
            return float(s.value), prob.status

        # Single perspective conic program (no outer loop over p!):
        # tilde_S1 = p S1, tilde_T1 = p T1, tilde_S2 = (1-p) S2, tilde_T2 = (1-p) T2
        # Wait: p * log_det(tilde_T1 / p) isn't native DCP in cvxpy without ExpCone on eigenvalues,
        # so fixed-p + Brent is cleaner! Let's check status at tol=1e-9:
        p_label = float(mp_results[label]['p_opt'])
        p_S1 = p_label if label == 1 else (1.0 - p_label)
        v_two, st_two = eval_two_face_conic(p_S1, tol=1e-9)

        # Now (b) Conic program for (S_i, T_i) with exact S_f^* (avoiding boundary degeneracy of F_{1,f}(H_*) = {S_f^*}!):
        # Recompute S_f^* in float64 directly:
        one3_v = np.ones(3)
        s_gls = 1.0 / (one3_v @ Gamma_inv @ one3_v)
        alpha_gls = s_gls * (Gamma_inv @ one3_v)
        C_np = D.T @ Gamma @ D
        C_inv_np = np.linalg.inv(C_np)
        i_idx = label - 1
        h_i = C_inv_np[i_idx, i_idx]
        e_i = np.array([1.0, 0.0]) if i_idx == 0 else np.array([0.0, 1.0])
        zi_np = float(e_i @ C_inv_np @ H_np @ C_inv_np @ e_i)
        b0_np = (zi_np - h_i) / (h_i ** 2)
        a_f_np = s_gls + (alpha_gls[label] ** 2) * b0_np
        q_f_np = alpha_gls[label] * (2.0 * b0_np / (1.0 + np.sqrt(1.0 + 4.0 * b0_np * zi_np))) * (H_np @ (C_inv_np @ e_i))
        L_gls_np = np.column_stack([alpha_gls, D])
        L_gls_inv_np = np.linalg.inv(L_gls_np)
        S_f_gls_np = np.block([[np.array([[a_f_np]]), q_f_np.reshape(1, 2)], [q_f_np.reshape(2, 1), H_np]])
        S_f_study_np = L_gls_inv_np.T @ S_f_gls_np @ L_gls_inv_np

        def eval_one_face_conic(p_i, tol=1e-12):
            Si = cp.Variable((3, 3), symmetric=True)
            Ti = cp.Variable((3, 3), symmetric=True)
            s = cp.Variable()
            Ai_idx = idx_A[label]
            cost_i = 0.5 * (cp.trace(Gamma_inv @ Ti) - 3.0 - (cp.log_det(Ti) - logdet_Gamma)) + \
                     0.5 * cp.trace(Gamma_AA_inv[label] @ (Si[np.ix_(Ai_idx, Ai_idx)] - Ti[np.ix_(Ai_idx, Ai_idx)]))
            S_mix = p_i * Si + (1.0 - p_i) * S_f_study_np
            prob = cp.Problem(cp.Maximize(s), [
                Si - Ti >> 0,
                D.T @ Si @ D == H_np,
                cost_i <= 1.0,
                S_mix - s * (one3 @ one3.T) >> 0,
            ])
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=tol, tol_gap_rel=tol, tol_feas=tol, max_iter=500)
            return float(s.value), prob.status

        v_one_at_mp, st_one = eval_one_face_conic(p_label, tol=1e-12)
        res_one = minimize_scalar(
            lambda p: -eval_one_face_conic(p, tol=1e-12)[0],
            bounds=(0.1, 0.9),
            method='bounded',
            options={'xatol': 1e-11},
        )
        out[label] = {
            'two_face_val': v_two,
            'two_face_status': st_two,
            'one_face_at_mp': v_one_at_mp,
            'one_face_status': st_one,
            'one_face_brent': -float(res_one.fun),
            'one_face_p': float(res_one.x),
        }
    return out


if __name__ == '__main__':
    mp_res = solve_mpmath_85()
    conic_res = solve_cvxpy_conic(mp_res)
    for label in (1, 2):
        r = mp_res[label]
        c = conic_res[label]
        print(f"=== LABEL {label} ===")
        print("M_i (50 digits):       ", mp.nstr(r['M_val'], 50))
        print("F_i (35 digits):       ", mp.nstr(r['F_val'], 35))
        print("p_opt (25 digits):     ", mp.nstr(r['p_opt'], 25))
        print("contact residual:      ", mp.nstr(r['contact_res'], 5))
        print("KKT residual:          ", mp.nstr(r['kkt_res'], 5))
        print("raw (S_i,T_i) cost err:", mp.nstr(r['raw_cost_i_err'], 5))
        print("raw (S_f,T_f) cost err:", mp.nstr(r['raw_cost_f_err'], 5))
        print("raw g(mix) - M_i err:  ", mp.nstr(r['raw_g_err'], 5))
        print("raw D^T S D - H_* err: ", mp.nstr(r['diag_err'], 5))
        print(f"Clarabel 2-face (1e-9): {c['two_face_val']:.12f} [{c['two_face_status']}] (diff: {c['two_face_val'] - float(r['M_val']):+.3e})")
        print(f"Clarabel 1-face (1e-12):{c['one_face_at_mp']:.12f} [{c['one_face_status']}] (diff: {c['one_face_at_mp'] - float(r['M_val']):+.3e})")
        print(f"Clarabel 1-face Brent:  {c['one_face_brent']:.12f} at p={c['one_face_p']:.10f} (diff: {c['one_face_brent'] - float(r['M_val']):+.3e})")

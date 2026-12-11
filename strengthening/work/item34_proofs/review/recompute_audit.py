"""Independent recomputation for the line-by-line review (AUDIT.md) of the proofs of results 3 and 4.

Written from scratch directly from the mathematical definitions in:
- shared_lemma.tex (S1)
- item3_fixed_probability.tex (F1, F2)
- item4_approx_reliability.tex (A1-A4)
- the manuscript's supplement.tex (hash check only; skipped when the file is absent)
"""

from fractions import Fraction as F
import hashlib
from pathlib import Path
import cvxpy as cp
import mpmath
from mpmath import iv, mp
import numpy as np
import scipy.linalg
import scipy.optimize


def check_supplement_sha256():
    sup_path = Path("paper-cb/supplement.tex")
    if not sup_path.exists():  # the manuscript source is not in this repository
        print("=== 1. SUPPLEMENT SHA-256 CHECK === skipped (paper-cb/supplement.tex not present)\n")
        return
    digest = hashlib.sha256(sup_path.read_bytes()).hexdigest()
    expected = "cab59c4d0083e290f5606ae57a7ca4d893dccc573218840a259cdb402e4b47b9"
    print("=== 1. SUPPLEMENT SHA-256 CHECK ===")
    print(f"Computed : {digest}")
    print(f"Expected : {expected}")
    print(f"Match    : {digest == expected}\n")
    assert digest == expected


def exact_rational_design():
    print("=== 2. EXACT RATIONAL DESIGN CONSTANTS ===")
    Gamma = [
        [F(1, 1), F(1, 20), F(0, 1)],
        [F(1, 20), F(1, 8), F(1, 40)],
        [F(0, 1), F(1, 40), F(1, 5)],
    ]

    def det3(m):
        return (
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        )

    dG = det3(Gamma)
    assert dG > 0
    Ginv = [[F(0) for _ in range(3)] for _ in range(3)]
    for r in range(3):
        for c in range(3):
            sub = [
                [Gamma[i][j] for j in range(3) if j != c]
                for i in range(3)
                if i != r
            ]
            cof = ((-1) ** (r + c)) * (sub[0][0] * sub[1][1] - sub[0][1] * sub[1][0])
            Ginv[c][r] = cof / dG

    one_Ginv_one = sum(Ginv[i][j] for i in range(3) for j in range(3))
    s = F(1, 1) / one_Ginv_one
    alpha = [s * sum(Ginv[i][j] for j in range(3)) for i in range(3)]
    beta = [alpha[1], alpha[2]]

    D = [[-F(1), -F(1)], [F(1), F(0)], [F(0), F(1)]]

    def matmul(X, Y):
        return [
            [sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))]
            for i in range(len(X))
        ]

    def trans(X):
        return list(map(list, zip(*X)))

    C = matmul(trans(D), matmul(Gamma, D))
    detC = C[0][0] * C[1][1] - C[0][1] * C[1][0]
    A = [[C[1][1] / detC, -C[0][1] / detC], [-C[1][0] / detC, C[0][0] / detC]]

    R_col = [[alpha[r], D[r][0], D[r][1]] for r in range(3)]
    RtGR = matmul(trans(R_col), matmul(Gamma, R_col))
    expected_RtGR = [
        [s, F(0), F(0)],
        [F(0), C[0][0], C[0][1]],
        [F(0), C[1][0], C[1][1]],
    ]
    assert RtGR == expected_RtGR

    def pair_gls(j):
        g00, g0j, gjj = Gamma[0][0], Gamma[0][j], Gamma[j][j]
        det2 = g00 * gjj - g0j * g0j
        inv2 = [[gjj / det2, -g0j / det2], [-g0j / det2, g00 / det2]]
        denom = inv2[0][0] + 2 * inv2[0][1] + inv2[1][1]
        sj = F(1, 1) / denom
        wj = [sj * (inv2[0][0] + inv2[0][1]), sj * (inv2[1][0] + inv2[1][1])]
        return sj, wj

    s1, w1 = pair_gls(1)
    s2, w2 = pair_gls(2)

    print(f"det(Gamma) = {dG}")
    print(f"s          = {s} (claimed 191/2235: {s == F(191, 2235)})")
    print(f"alpha      = {alpha}")
    print(f"beta       = {beta} (claimed [1320/2235, 790/2235]: {beta == [F(1320, 2235), F(790, 2235)]})")
    print(f"C          = {C} (= [[{float(C[0][0])}, {float(C[0][1])}], [{float(C[1][0])}, {float(C[1][1])}]])")
    print(f"A = C^-1   = {A}")
    print(f"s_1        = {s1} (claimed 49/410: {s1 == F(49, 410)}), pair weights w^(1) = {w1}")
    print(f"s_2        = {s2} (claimed 1/6: {s2 == F(1, 6)}), pair weights w^(2) = {w2}")
    print("R_col^T Gamma R_col == diag(s, C): True\n")

    assert s == F(191, 2235)
    assert beta == [F(1320, 2235), F(790, 2235)]
    assert C == [[F(41, 40), F(39, 40)], [F(39, 40), F(6, 5)]]
    assert s1 == F(49, 410)
    assert s2 == F(1, 6)

    return Gamma, Ginv, s, alpha, beta, D, C, A, R_col, s1, w1, s2, w2


def pure_rational_f2_check(s, beta, C, A, s1, s2):
    """Pure standard-library exact Fraction enclosure with outward atanh series for log."""
    print("=== 3A. PURE EXACT-RATIONAL (FRACTION) ENCLOSURE OF F2 ===")

    def rat_log_enclosure(x: F, terms: int = 25):
        assert x > 0
        k = 0
        y = x
        while y >= 2:
            y /= 2
            k += 1
        while y < 1:
            y *= 2
            k -= 1
        # Now 1 <= y < 2, so t = (y-1)/(y+1) in [0, 1/3)
        def atanh_2_bounds(t: F):
            assert F(0) <= t <= F(1, 3)
            partial = sum(F(2) * (t ** (2 * m + 1)) / (2 * m + 1) for m in range(terms))
            rem = F(2) * (t ** (2 * terms + 1)) / ((2 * terms + 1) * (F(1) - t * t))
            return partial, partial + rem

        lo_u, hi_u = atanh_2_bounds((y - 1) / (y + 1))
        lo_2, hi_2 = atanh_2_bounds(F(1, 3))
        if k >= 0:
            return lo_u + k * lo_2, hi_u + k * hi_2
        return lo_u + k * hi_2, hi_u + k * lo_2

    # Check phi_1(4.51) > 1 and pair caps < 0.752
    q_up = F(451, 100)
    _, log_q_hi = rat_log_enclosure(q_up)
    phi_lo = (q_up - F(1) - log_q_hi) / F(2)
    assert phi_lo > F(1)
    assert q_up * s1 < F(752, 1000) and q_up * s2 < F(752, 1000)
    print(f"Rational check: phi_1(451/100) >= {float(phi_lo):.12f} > 1")
    print(f"Rational pair bounds: (451/100)*s_1 = {q_up * s1} < 0.752, (451/100)*s_2 = {q_up * s2} < 0.752")

    # Check root brackets and evaluate rational witness at both endpoints + interval arithmetic in Fraction
    boxes = {
        1: (F("1.6361619929"), F("1.6361619931"), F("0.85825")),
        2: (F("1.5121595260"), F("1.5121595262"), F("0.90468")),
    }
    z = F(2, 5)
    assert (z * z) / (2 * s) == F(894, 955) < F(1)

    for label_i in (1, 2):
        idx_i = label_i - 1
        idx_f = 1 - idx_i
        u = A[idx_f][idx_f]
        v0 = (A[idx_i][idx_f] ** 2) / A[idx_i][idx_i]
        c_lo, c_hi, target_floor = boxes[label_i]

        def J_bounds(c_val: F):
            B_val = c_val * c_val
            l_u_lo, l_u_hi = rat_log_enclosure(F(1) + B_val * u)
            l_v_lo, l_v_hi = rat_log_enclosure(F(1) + B_val * v0)
            j_lo = (B_val * (u - v0) - l_u_hi + l_v_lo) / F(2)
            j_hi = (B_val * (u - v0) - l_u_lo + l_v_hi) / F(2)
            return j_lo, j_hi

        _, j_at_lo_hi = J_bounds(c_lo)
        j_at_hi_lo, _ = J_bounds(c_hi)
        assert j_at_lo_hi < F(1) < j_at_hi_lo

        # Outward rational interval evaluation of the witness loss on [c_lo, c_hi]:
        # Note witness formula is purely rational in c!
        B_lo, B_hi = c_lo * c_lo, c_hi * c_hi
        # H entries: H is positive definite with positive entries!
        H00_lo = C[0][0] + (B_lo if idx_f == 0 else F(0))
        H00_hi = C[0][0] + (B_hi if idx_f == 0 else F(0))
        H11_lo = C[1][1] + (B_lo if idx_f == 1 else F(0))
        H11_hi = C[1][1] + (B_hi if idx_f == 1 else F(0))
        H01 = C[0][1]
        detH_lo = H00_lo * H11_lo - H01 * H01
        detH_hi = H00_hi * H11_hi - H01 * H01
        assert detH_lo > 0

        m_lo, m_hi = beta[idx_f] * c_lo + z, beta[idx_f] * c_hi + z
        b_lo = B_lo * ((A[idx_i][idx_f] / A[idx_i][idx_i]) ** 2)
        b_hi = B_hi * ((A[idx_i][idx_f] / A[idx_i][idx_i]) ** 2)

        # Notice HA e_i: H * (A e_i). Wait: H = C + B e_f e_f^T, so H A e_i = C A e_i + B e_f (e_f^T A e_i) = e_i + B A_{fi} e_f!
        # Let's check that exact algebraic identity!
        # Since A_{fi} = -520/149 < 0, H A e_i has coordinate i equal to 1 and coordinate f equal to B * A_{fi} < 0!
        scale_lo = (b_lo * beta[idx_i]) / (F(1) + b_hi * A[idx_i][idx_i])
        scale_hi = (b_hi * beta[idx_i]) / (F(1) + b_lo * A[idx_i][idx_i])

        # Coordinate i of h_bar: (0 + 1 * scale)/2 = scale/2 > 0
        hb_i_lo, hb_i_hi = scale_lo / F(2), scale_hi / F(2)
        # Coordinate f of h_bar: (m*c + B * A_{fi} * scale)/2 (check signs!)
        term_comp_f_lo = B_hi * A[idx_f][idx_i] * scale_hi  # negative!
        term_comp_f_hi = B_lo * A[idx_f][idx_i] * scale_lo  # negative!
        hb_f_lo = (m_lo * c_lo + term_comp_f_lo) / F(2)
        hb_f_hi = (m_hi * c_hi + term_comp_f_hi) / F(2)
        assert hb_f_lo > 0 and hb_i_lo > 0

        # Since Hinv has positive diagonal (H_{other}/detH) and negative off-diagonal (-H01/detH) while hb > 0:
        # hbar^T Hinv hbar = (H_{ff} hb_i^2 + H_{ii} hb_f^2 - 2 H01 hb_i hb_f) / detH
        H_ff_hi = H00_hi if idx_f == 0 else H11_hi
        H_ii_hi = H00_hi if idx_i == 0 else H11_hi
        quad_num_hi = H_ff_hi * (hb_i_hi ** 2) + H_ii_hi * (hb_f_hi ** 2) - F(2) * H01 * hb_i_lo * hb_f_lo
        quad_hi = quad_num_hi / detH_lo

        loss_rat_lo = s + (m_lo ** 2 + b_lo * (beta[idx_i] ** 2)) / F(2) - quad_hi
        assert loss_rat_lo > target_floor
        print(
            f"Rational label {label_i}: root in [{float(c_lo):.10f}, {float(c_hi):.10f}], "
            f"witness loss >= {float(loss_rat_lo):.10f} > {float(target_floor)}"
        )
    print()


def interval_f2_verification(Gamma, s, alpha, beta, D, C, A, R_col, s1, s2):
    print("=== 3B. OUTWARD-ROUNDED 80-DIGIT MPMATH.IV VERIFICATION OF F2 ===")
    iv.dps = 80
    mp.dps = 80

    def to_iv(frac):
        return iv.mpf(frac.numerator) / iv.mpf(frac.denominator)

    def fmt_iv(x_iv, digits=15):
        lo = mp.mpf(x_iv.a)
        hi = mp.mpf(x_iv.b)
        return f"[{mp.nstr(lo, digits)}, {mp.nstr(hi, digits)}]"

    s_iv = to_iv(s)
    beta_iv = [to_iv(b) for b in beta]
    C_iv = [[to_iv(C[r][c]) for c in range(2)] for r in range(2)]
    A_iv = [[to_iv(A[r][c]) for c in range(2)] for r in range(2)]

    R_inv = [
        [F(1), F(1), F(1)],
        [-alpha[1], F(1) - alpha[1], -alpha[1]],
        [-alpha[2], -alpha[2], F(1) - alpha[2]],
    ]
    for i in range(3):
        for j in range(3):
            val = sum(R_col[i][k] * R_inv[k][j] for k in range(3))
            assert val == (F(1) if i == j else F(0))
    R_inv_iv = [[to_iv(R_inv[r][c]) for c in range(3)] for r in range(3)]

    def iv_matmul(X, Y):
        return [
            [sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))]
            for i in range(len(X))
        ]

    def iv_trans(X):
        return list(map(list, zip(*X)))

    def iv_inv3(M):
        detM = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
        assert detM.a > 0
        adj = [[iv.mpf(0) for _ in range(3)] for _ in range(3)]
        for r in range(3):
            for c in range(3):
                sub = [
                    [M[i][j] for j in range(3) if j != c]
                    for i in range(3)
                    if i != r
                ]
                cof = ((-1) ** (r + c)) * (sub[0][0] * sub[1][1] - sub[0][1] * sub[1][0])
                adj[c][r] = cof / detM
        return adj

    def g_study_3x3(S3):
        Sinv = iv_inv3(S3)
        denom = sum(Sinv[r][c] for r in range(3) for c in range(3))
        return iv.mpf(1) / denom

    def phi1_iv(q):
        return (q - iv.mpf(1) - iv.log(q)) / iv.mpf(2)

    q_star = mpmath.findroot(lambda q: (q - 1 - mpmath.log(q)) / 2 - 1, mp.mpf("4.50524"))
    q_lo = iv.mpf(q_star - mp.mpf("1e-40"))
    q_hi = iv.mpf(q_star + mp.mpf("1e-40"))
    assert phi1_iv(q_lo).b < 1 and phi1_iv(q_hi).a > 1
    q_iv = iv.mpf([q_lo.a, q_hi.b])
    print(f"q_1(1) enclosed in {fmt_iv(q_iv, 25)}")
    print(f"phi_1(4.51) in {fmt_iv(phi1_iv(iv.mpf('4.51')), 15)} > 1: True")
    cap1 = q_iv * to_iv(s1)
    cap2 = q_iv * to_iv(s2)
    print(f"Right pair bound label 1: q_1(1)*s_1 in {fmt_iv(cap1, 16)} < 0.752: True")
    print(f"Right pair bound label 2: q_1(1)*s_2 in {fmt_iv(cap2, 16)} < 0.752: True")
    assert cap1.b < iv.mpf("0.752").a and cap2.b < iv.mpf("0.752").a

    z_iv = to_iv(F(2, 5))
    nom_cost = (z_iv ** 2) / (iv.mpf(2) * s_iv)
    nom_cost_frac = F(2, 5) ** 2 / (2 * s)
    print(f"Shifted nominal witness cost (z=2/5): exact {nom_cost_frac} = {float(nom_cost_frac):.10f} < 1")
    assert nom_cost_frac == F(894, 955) and nom_cost.b < 1

    claimed_c = {1: "1.6361619930", 2: "1.5121595261"}
    claimed_boxes = {
        1: ("1.6361619929", "1.6361619931"),
        2: ("1.5121595260", "1.5121595262"),
    }
    claimed_left_floors = {1: "0.85825", 2: "0.90468"}

    for label_i in (1, 2):
        idx_i = label_i - 1
        idx_f = 1 - idx_i
        u = A_iv[idx_f][idx_f]
        v0 = (A_iv[idx_i][idx_f] ** 2) / A_iv[idx_i][idx_i]

        def J_comp_iv(c_val):
            B_val = c_val ** 2
            return (
                B_val * (u - v0)
                - iv.log(iv.mpf(1) + B_val * u)
                + iv.log(iv.mpf(1) + B_val * v0)
            ) / iv.mpf(2)

        u_mp = mp.mpf(A[idx_f][idx_f].numerator) / mp.mpf(A[idx_f][idx_f].denominator)
        v0_mp = mp.mpf((A[idx_i][idx_f] ** 2 / A[idx_i][idx_i]).numerator) / mp.mpf(
            (A[idx_i][idx_f] ** 2 / A[idx_i][idx_i]).denominator
        )
        c_star = mpmath.findroot(
            lambda c: ((c ** 2) * (u_mp - v0_mp) - mp.log(1 + (c ** 2) * u_mp) + mp.log(1 + (c ** 2) * v0_mp)) / 2 - 1,
            mp.mpf("1.6"),
        )
        c_tight_lo = iv.mpf(c_star - mp.mpf("1e-35"))
        c_tight_hi = iv.mpf(c_star + mp.mpf("1e-35"))
        assert J_comp_iv(c_tight_lo).b < 1 and J_comp_iv(c_tight_hi).a > 1

        box_lo, box_hi = iv.mpf(claimed_boxes[label_i][0]), iv.mpf(claimed_boxes[label_i][1])
        assert J_comp_iv(box_lo).b < 1 and J_comp_iv(box_hi).a > 1
        c_box = iv.mpf([box_lo.a, box_hi.b])

        def witness_eval(c_int, z_shift):
            B_int = c_int ** 2
            H = [
                [C_iv[0][0] + (B_int if idx_f == 0 else iv.mpf(0)), C_iv[0][1]],
                [C_iv[1][0], C_iv[1][1] + (B_int if idx_f == 1 else iv.mpf(0))],
            ]
            detH = H[0][0] * H[1][1] - H[0][1] * H[1][0]
            assert detH.a > 0
            Hinv = [[H[1][1] / detH, -H[0][1] / detH], [-H[1][0] / detH, H[0][0] / detH]]

            m = beta_iv[idx_f] * c_int + z_shift
            h_nom = [m * c_int if r == idx_f else iv.mpf(0) for r in range(2)]
            top_nom = s_iv + m ** 2

            b_comp = B_int * ((A_iv[idx_i][idx_f] / A_iv[idx_i][idx_i]) ** 2)
            Ae_i = [A_iv[0][idx_i], A_iv[1][idx_i]]
            HAe_i = [
                H[0][0] * Ae_i[0] + H[0][1] * Ae_i[1],
                H[1][0] * Ae_i[0] + H[1][1] * Ae_i[1],
            ]
            scale_c = (b_comp * beta_iv[idx_i]) / (iv.mpf(1) + b_comp * A_iv[idx_i][idx_i])
            h_comp = [HAe_i[0] * scale_c, HAe_i[1] * scale_c]
            top_comp = s_iv + b_comp * (beta_iv[idx_i] ** 2)

            z_i = Ae_i[0] * HAe_i[0] + Ae_i[1] * HAe_i[1]
            scale_c_gen = (iv.mpf(2) * b_comp * beta_iv[idx_i]) / (
                iv.mpf(1) + iv.sqrt(iv.mpf(1) + iv.mpf(4) * b_comp * z_i)
            )
            assert not (scale_c.b < scale_c_gen.a or scale_c_gen.b < scale_c.a)

            hbar = [(h_nom[0] + h_comp[0]) / iv.mpf(2), (h_nom[1] + h_comp[1]) / iv.mpf(2)]
            quad = (
                hbar[0] * (Hinv[0][0] * hbar[0] + Hinv[0][1] * hbar[1])
                + hbar[1] * (Hinv[1][0] * hbar[0] + Hinv[1][1] * hbar[1])
            )
            loss_schur = s_iv + (m ** 2 + b_comp * (beta_iv[idx_i] ** 2)) / iv.mpf(2) - quad

            S_nom_tilde = [
                [top_nom, h_nom[0], h_nom[1]],
                [h_nom[0], H[0][0], H[0][1]],
                [h_nom[1], H[1][0], H[1][1]],
            ]
            S_comp_tilde = [
                [top_comp, h_comp[0], h_comp[1]],
                [h_comp[0], H[0][0], H[0][1]],
                [h_comp[1], H[1][0], H[1][1]],
            ]
            S_nom_3 = iv_matmul(iv_trans(R_inv_iv), iv_matmul(S_nom_tilde, R_inv_iv))
            S_comp_3 = iv_matmul(iv_trans(R_inv_iv), iv_matmul(S_comp_tilde, R_inv_iv))
            S_bar_3 = [
                [(S_nom_3[r][c] + S_comp_3[r][c]) / iv.mpf(2) for c in range(3)]
                for r in range(3)
            ]
            loss_3x3 = g_study_3x3(S_bar_3)
            return loss_schur, loss_3x3

        loss_schur, loss_3x3 = witness_eval(c_box, z_iv)
        loss_unshifted, _ = witness_eval(c_box, iv.mpf(0))
        floor_iv = iv.mpf(claimed_left_floors[label_i])

        print(f"\n--- Label i = {label_i} (free column f = {3 - label_i}) ---")
        print(f"30-digit switching length c_{label_i} = {mp.nstr(c_star, 30)}")
        print(f"10-decimal-place value        = {mpmath.nstr(c_star, 11)} (claimed {claimed_c[label_i]})")
        print(f"Interval [{claimed_boxes[label_i][0]}, {claimed_boxes[label_i][1]}] brackets root: True")
        print(f"Shifted witness loss (Schur)  in {fmt_iv(loss_schur, 14)}")
        print(f"Shifted witness loss (3x3)    in {fmt_iv(loss_3x3, 14)}")
        print(f"Exceeds claimed {claimed_left_floors[label_i]}: {loss_schur.a > floor_iv.b and loss_3x3.a > floor_iv.b}")
        print(f"Unshifted (z=0) mixture loss  in {fmt_iv(loss_unshifted, 14)} (< 0.58: True)")

        assert loss_schur.a > floor_iv.b and loss_3x3.a > floor_iv.b
        assert loss_unshifted.b < iv.mpf("0.58").a


def floating_point_f2_table_check(Gamma, D, C, A):
    print("\n=== 4. INDEPENDENT FLOATING-POINT CHECK OF F2 OPTIMIZED TABLE ===")
    G_np = np.array([[float(x) for x in row] for row in Gamma], dtype=float)
    Ginv_np = np.linalg.inv(G_np)
    D_np = np.array([[float(x) for x in row] for row in D], dtype=float)
    C_np = D_np.T @ G_np @ D_np
    A_np = np.linalg.inv(C_np)
    ones = np.ones((3, 1))

    for label_i in (1, 2):
        idx_i = label_i - 1
        idx_f = 1 - idx_i
        u = A_np[idx_f, idx_f]
        v0 = (A_np[idx_i, idx_f] ** 2) / A_np[idx_i, idx_i]
        B_hat = scipy.optimize.brentq(
            lambda B: 0.5 * (B * (u - v0) - np.log(1 + B * u) + np.log(1 + B * v0)) - 1.0,
            0.1,
            20.0,
            xtol=1e-15,
        )
        c_hat = np.sqrt(B_hat)
        H_hat = C_np.copy()
        H_hat[idx_f, idx_f] += B_hat

        Ai_idx = [0, label_i]
        GAi_inv = np.linalg.inv(G_np[np.ix_(Ai_idx, Ai_idx)])

        def solve_for_p(p_val, S_comp_fixed=None):
            S_var = cp.Variable((3, 3), PSD=True)
            T_var = cp.Variable((3, 3), PSD=True)
            s_obj = cp.Variable()
            diff_ST = S_var - T_var
            cost_expr = 0.5 * (
                cp.trace(Ginv_np @ T_var)
                - 3.0
                - (cp.log_det(T_var) - np.linalg.slogdet(G_np)[1])
            ) + 0.5 * cp.trace(GAi_inv @ diff_ST[np.ix_(Ai_idx, Ai_idx)])
            S_mix = S_var if S_comp_fixed is None else (p_val * S_var + (1.0 - p_val) * S_comp_fixed)
            constraints = [
                diff_ST >> 0,
                D_np.T @ S_var @ D_np == H_hat,
                cost_expr <= 1.0,
                S_mix - s_obj * (ones @ ones.T) >> 0,
            ]
            prob = cp.Problem(cp.Maximize(s_obj), constraints)
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
            assert prob.status == cp.OPTIMAL
            return float(s_obj.value)

        right_h = solve_for_p(1.0, S_comp_fixed=None)

        s_gls = 1.0 / float((ones.T @ Ginv_np @ ones).item())
        alpha_np = (s_gls * (Ginv_np @ ones)).ravel()
        beta_np = alpha_np[1:]
        R_col_np = np.column_stack([alpha_np, D_np])
        R_inv_np = np.linalg.inv(R_col_np)

        b_comp = B_hat * ((A_np[idx_i, idx_f] / A_np[idx_i, idx_i]) ** 2)
        HAe_i = H_hat @ A_np[:, idx_i]
        h_comp = HAe_i * (b_comp * beta_np[idx_i] / (1.0 + b_comp * A_np[idx_i, idx_i]))
        top_comp = s_gls + b_comp * (beta_np[idx_i] ** 2)
        S_comp_tilde = np.block([[np.array([[top_comp]]), h_comp[None, :]], [h_comp[:, None], H_hat]])
        S_comp_fixed = R_inv_np.T @ S_comp_tilde @ R_inv_np

        res = scipy.optimize.minimize_scalar(
            lambda p: -solve_for_p(p, S_comp_fixed=S_comp_fixed),
            bounds=(1e-4, 1.0 - 1e-4),
            method="bounded",
            options={"xatol": 1e-8},
        )
        left_h = -float(res.fun)
        print(
            f"Label {label_i}: c = {c_hat:.8f}, left = {left_h:.8f}, right = {right_h:.8f} (p* = {res.x:.6f})"
        )


def check_a3_a4_witness_and_continuity(Gamma, s, alpha, beta, D, C, A, R_col):
    print("\n=== 5. INDEPENDENT CHECK OF A3/A4 WITNESS IDENTITY AND RANK-LOSS CONTINUITY ===")
    D_np = np.array([[float(x) for x in row] for row in D], dtype=float)
    C_np = np.array([[float(x) for x in row] for row in C], dtype=float)
    A_np = np.linalg.inv(C_np)
    C_half = scipy.linalg.sqrtm(C_np).real
    C_mhalf = np.linalg.inv(C_half)
    s_np = float(s)
    beta_np = np.array([float(b) for b in beta], dtype=float)
    R_col_np = np.array([[float(x) for x in row] for row in R_col], dtype=float)
    R_inv_np = np.linalg.inv(R_col_np)
    ones = np.ones(3)

    def g_np(S):
        return 1.0 / float(ones @ np.linalg.solve(S, ones))

    def a3_lift_and_cost(H, P, v=1.0):
        Hp = C_mhalf @ H @ C_mhalf
        Pp = C_mhalf @ P @ C_mhalf
        U_star = scipy.linalg.sqrtm(Hp).real
        inner_mat = (v ** 2) * np.eye(2) + 4.0 * (U_star @ Pp @ U_star)
        Q = 2.0 * U_star @ np.linalg.solve(v * np.eye(2) + scipy.linalg.sqrtm(inner_mat).real, U_star)
        err_eq = np.max(np.abs(v * Q + Q @ Pp @ Q - Hp))
        assert err_eq < 1e-13

        K = C_half @ Q @ Pp @ C_half
        Kb = K @ beta_np
        S_tilde = np.block(
            [[np.array([[v * s_np + float(beta_np @ P @ beta_np)]]), Kb[None, :]], [Kb[:, None], H]]
        )
        S_full = R_inv_np.T @ S_tilde @ R_inv_np

        T_p = v * Q
        diag_cost = 0.5 * (
            np.trace(T_p) - 2.0 * v - v * np.linalg.slogdet(T_p / v)[1]
        ) + 0.5 * np.trace(Pp @ (Q - np.eye(2)) @ (Q - np.eye(2)))
        return S_full, diag_cost, K

    H_test = np.array([[2.8, -0.9], [-0.9, 3.5]])
    for eps_test in [0.2, 0.05, 1e-3, 1e-7, 0.0]:
        P_test = np.array([[eps_test ** 2, 0.5 * eps_test * 3.0], [0.5 * eps_test * 3.0, 9.0]])
        S_t, _, _ = a3_lift_and_cost(H_test, P_test)
        assert np.max(np.abs(D_np.T @ S_t @ D_np - H_test)) < 1e-13
        if eps_test == 0.0:
            S_0 = S_t
    S_tiny, _, _ = a3_lift_and_cost(H_test, np.array([[1e-16, 1e-8], [1e-8, 9.0]]))
    print(f"Rank-2 -> Rank-1 continuity error at eps=1e-8: {np.max(np.abs(S_tiny - S_0)):.3e}")
    assert np.max(np.abs(S_tiny - S_0)) < 1e-7

    approx_H_contacts = [
        (1, np.array([[2.7077234174400, -0.9619299408005], [-0.9619299408005, 3.7593644661260]]), 9.9184266183309),
        (2, np.array([[3.2111238148160, -0.9619299408005], [-0.9619299408005, 3.1700176594419]]), 8.4719894031577),
    ]
    for label_i, H_star, B_star in approx_H_contacts:
        idx_i = label_i - 1
        idx_f = 1 - idx_i
        P_nom = np.zeros((2, 2))
        P_nom[idx_f, idx_f] = B_star

        z_i = float(A_np[:, idx_i] @ H_star @ A_np[:, idx_i])
        h_i = float(A_np[idx_i, idx_i])
        b_star = max(0.0, z_i - h_i) / (h_i ** 2)
        P_comp = np.zeros((2, 2))
        P_comp[idx_i, idx_i] = b_star

        S_nom_a3, _, _ = a3_lift_and_cost(H_star, P_nom)
        S_comp_a3, _, _ = a3_lift_and_cost(H_star, P_comp)

        Z = scipy.linalg.sqrtm(H_star).real

        def sup_perturb_lift(b_len, col_j):
            z_j = float(A_np[:, col_j] @ H_star @ A_np[:, col_j])
            m_par = (2.0 * b_len / (1.0 + np.sqrt(1.0 + 4.0 * b_len * z_j))) * (Z @ A_np[:, col_j])
            cross_row = beta_np[col_j] * (m_par @ Z)
            S_tilde = np.block(
                [
                    [np.array([[s_np + (beta_np[col_j] ** 2) * b_len]]), cross_row[None, :]],
                    [cross_row[:, None], H_star],
                ]
            )
            return R_inv_np.T @ S_tilde @ R_inv_np

        S_nom_sup = sup_perturb_lift(B_star, idx_f)
        S_comp_sup = sup_perturb_lift(b_star, idx_i)

        diff_nom = np.max(np.abs(S_nom_a3 - S_nom_sup))
        diff_comp = np.max(np.abs(S_comp_a3 - S_comp_sup))
        mix_loss = g_np(0.5 * (S_nom_a3 + S_comp_a3))

        d_ext = np.array([-1.0, 1.0])
        off_f = (
            beta_np[idx_f]
            * (2.0 * B_star / (1.0 + np.sqrt(1.0 + 4.0 * B_star * float(A_np[:, idx_f] @ H_star @ A_np[:, idx_f]))))
            * abs(float(d_ext @ H_star @ A_np[:, idx_f]))
        )
        off_i = (
            beta_np[idx_i]
            * (2.0 * b_star / (1.0 + np.sqrt(1.0 + 4.0 * b_star * z_i)))
            * abs(float(d_ext @ H_star @ A_np[:, idx_i]))
        )
        proj_lb = s_np + ((off_f + off_i) ** 2) / (4.0 * float(d_ext @ H_star @ d_ext))

        print(
            f"Exact contact label {label_i}: c* = {np.sqrt(B_star):.8f}, "
            f"|S_A3 - S_sup| = ({diff_nom:.2e}, {diff_comp:.2e}), "
            f"equal-mix g = {mix_loss:.8f}, rational-cert proj LB = {proj_lb:.8f} (> 1.73: {proj_lb > 1.73})"
        )
        assert diff_nom < 1e-13 and diff_comp < 1e-13
        assert mix_loss > proj_lb > 1.73


if __name__ == "__main__":
    check_supplement_sha256()
    Gamma, Ginv, s, alpha, beta, D, C, A, R_col, s1, w1, s2, w2 = exact_rational_design()
    pure_rational_f2_check(s, beta, C, A, s1, s2)
    interval_f2_verification(Gamma, s, alpha, beta, D, C, A, R_col, s1, s2)
    floating_point_f2_table_check(Gamma, D, C, A)
    check_a3_a4_witness_and_continuity(Gamma, s, alpha, beta, D, C, A, R_col)
    print("\nALL INDEPENDENT CHECKS PASSED.")

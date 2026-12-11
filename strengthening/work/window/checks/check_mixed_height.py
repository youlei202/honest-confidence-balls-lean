"""Independent check of the closed mixed height at contact for the worked design.
Question: the manuscript's table has 1.95153 and 2.02179 for the left limit; the first derivation (../derivation/REPORT.md)
and the review (../review/AUDIT.md) have 1.95154879 and 2.02182178.  The height is a maximum, so one feasible point
above the table's value settles the direction; the optimiser then gives an independent value.

Construction, in the coordinates (all-study GLS combination, differences), R = [alpha, D]:
  a full Gram S with diagnostic block H* is  [[a, q'], [q, H*]],  g(S) = a - q' H*^{-1} q;
  cost on the face whose biased study is k:  W_Gamma(S) - phi(z/h) 1{z > h},  h = e_k' Gamma^{-1} e_k,
  z = e_k' Gamma^{-1} S Gamma^{-1} e_k,  W_Gamma(S) = [tr(Gamma^{-1}S) - 3 - log det(Gamma^{-1}S)]/2,
  phi(x) = (x - 1 - log x)/2;
  typical lift for a bias of squared length b in study k:  a = s + alpha_k^2 b,
  q = alpha_k * 2b/(1 + sqrt(1 + 4 b z_k)) * H* C^{-1} e_k   (supplement, lines 1774-1780).
Contact data (H*, B*, competing length) come from check_window_constants.contact in this folder; nothing is read
from the scripts of the derivations or of the review.  Sanity targets: the equal mixture of the two typical lifts must give the manuscript's witness
values 1.80142861 and 1.90179181; the competing typical lift must have cost one, and the nominal typical lift
cost below one (.831 and .879: it is strictly inside the constraint, which is why the mixed height exceeds the witness).
All values are floating-point evaluations, not interval-certified."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy import optimize
import check_window_constants as cw

G = np.array(cw.G.tolist(), float); D = np.array(cw.D.tolist(), float)
Gi = np.linalg.inv(G); one = np.ones(3)
s = 1/(one@Gi@one); alpha = s*Gi@one
C = D.T@G@D; Ci = np.linalg.inv(C)
R = np.column_stack([alpha, D]); Rinv = np.linalg.inv(R)
assert np.allclose(R.T@G@R, np.block([[np.array([[s]]), np.zeros((1, 2))], [np.zeros((2, 1)), C]]), atol=1e-13)

def phi(x): return (x - 1 - np.log(x))/2

def full(a, q, H):                      # study coordinates from (GLS, differences) coordinates
    St = np.block([[np.array([[a]]), q[None, :]], [q[:, None], H]])
    return Rinv.T@St@Rinv

def cost(S, k):                         # k = biased study (1 or 2)
    if np.min(np.linalg.eigvalsh(S)) <= 0: return np.inf
    M = Gi@S; W = (np.trace(M) - 3 - np.log(np.linalg.det(M)))/2
    h = Gi[k, k]; z = Gi[k]@S@Gi[k]
    return W - (phi(z/h) if z > h else 0.0)

def typical(b, k, H):                   # typical lift for squared bias length b in study k
    e = np.zeros(2); e[k - 1] = 1; zk = Ci[k - 1]@H@Ci[k - 1]
    return s + alpha[k]**2*b, alpha[k]*2*b/(1 + np.sqrt(1 + 4*b*zk))*(H@Ci@e)

def g(a, q, H): return a - q@np.linalg.solve(H, q)

for i in (1, 2):
    x, B, t, jf, ji = cw.contact(i)
    f = 3 - i
    H = np.array([[float(x[0]), float(x[1])], [float(x[1]), float(x[2])]]); B = float(B)
    bcomp = float(cw.b0(x, ji))
    an, qn = typical(B, f, H); ac, qc = typical(bcomp, i, H)
    Sn, Sc = full(an, qn, H), full(ac, qc, H)
    print(f"label {i}: B* = {B:.12f}, competing squared length = {bcomp:.12f}")
    print(f"  cost of the typical nominal lift (biased study {f}): {cost(Sn, f):.12f};  of the competing lift (biased study {i}): {cost(Sc, i):.12f}")
    print(f"  g(nominal typical) = {g(an, qn, H):.8f}, g(competing) = {g(ac, qc, H):.8f}, equal mixture = {g((an+ac)/2, (qn+qc)/2, H):.8f}")
    def val(y):
        a, q1, q2, p = y; q = np.array([q1, q2])
        return g(p*a + (1 - p)*ac, p*q + (1 - p)*qc, H)
    cons = [{'type': 'ineq', 'fun': lambda y: 1 - cost(full(y[0], np.array(y[1:3]), H), f)}]
    best = None
    for p0 in (.3, .5, .7):
        for sc in (1.0, 1.3):
            y0 = [an*sc, qn[0], qn[1], p0]
            res = optimize.minimize(lambda y: -val(y), y0, method='SLSQP', constraints=cons, bounds=[(1e-6, 50), (-20, 20), (-20, 20), (0, 1)],
                                    options={'maxiter': 2000, 'ftol': 1e-16})
            c = cost(full(res.x[0], np.array(res.x[1:3]), H), f)
            if c <= 1 + 1e-10 and (best is None or val(res.x) > val(best)): best = res.x
    a, q1, q2, p = best; c = cost(full(a, np.array([q1, q2]), H), f)
    print(f"  optimiser: mixed height = {val(best):.10f} at p = {p:.8f}, cost of the true-face lift = {c:.12f}")
    # a strictly feasible point, for a one-sided statement that does not rely on the optimiser having converged
    lam = 1e-7; y = np.array([(1 - lam)*a + lam*an, (1 - lam)*q1 + lam*qn[0], (1 - lam)*q2 + lam*qn[1], p])
    for _ in range(60):
        cy = cost(full(y[0], y[1:3], H), f)
        if cy < 1 - 1e-12: break
        y[:3] = .5*y[:3] + .5*np.array([s, 0, 0]) if False else (1 - 2*lam)*y[:3] + 2*lam*np.array([an, qn[0], qn[1]]); lam *= 2
    cy = cost(full(y[0], y[1:3], H), f)
    assert cy < 1 - 1e-12, "no strictly feasible point found"
    print(f"  feasible point with cost {cy:.12f} < 1: value {val(y):.10f}")

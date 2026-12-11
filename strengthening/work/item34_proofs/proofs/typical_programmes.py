"""Floating contact heights: fix the unique competitor lift; fit the true face."""
import warnings
import cvxpy as cp
import numpy as np
from scipy.optimize import brentq, minimize_scalar

G = np.array([[1., .05, 0.], [.05, .125, .025], [0., .025, .2]])
D = np.array([[-1., -1.], [1., 0.], [0., 1.]])
C = D.T @ G @ D
A = np.linalg.inv(C)
alpha = np.linalg.solve(G, np.ones(3))
sigma = 1 / alpha.sum()
alpha *= sigma
back = np.linalg.inv(np.column_stack((alpha, D)))

def contact_data(i):
    f = 1-i
    u = A[f, f]
    v = A[i, f]**2 / A[i, i]
    B = brentq(lambda B: (B*(u-v)+np.log1p(B*v)-np.log1p(B*u))/2-1, 0., 16.)
    H = C.copy()
    H[f, f] += B
    b = B*(A[i, f]/A[i, i])**2
    h = H @ A[:, i] * b * alpha[i+1]/(1+b*A[i, i])
    s = sigma + b*alpha[i+1]**2
    comp = back.T @ np.block([[np.array([[s]]), h[None,:]], [h[:,None], H]]) @ back
    return B, H, comp

def solve_height(i, H, comp):
    clean = [0, i+1]
    penalty = np.zeros_like(G)
    penalty[np.ix_(clean,clean)] = np.linalg.inv(G[np.ix_(clean,clean)])
    S = cp.Variable((3,3), symmetric=True)
    T = cp.Variable((3,3), symmetric=True)
    p = cp.Parameter(nonneg=True)
    value = cp.Variable()
    mix = p*S + (1-p)*comp
    cost = (cp.trace(np.linalg.inv(G)@T) - 3 - cp.log_det(T)
            + np.linalg.slogdet(G)[1] + cp.trace(penalty@(S-T)))/2
    constraints = [cost<=1, S-T >> 0, D.T@S@D==H, mix-value*np.ones((3,3)) >> 0]
    problem = cp.Problem(cp.Maximize(value), constraints)
    def fit(weight):
        p.value = weight
        problem.solve(solver="CLARABEL", max_iter=400, tol_gap_rel=2e-9,
                      tol_gap_abs=2e-9, tol_feas=2e-9, warm_start=False)
        if problem.status not in ("optimal","optimal_inaccurate"):
            raise ArithmeticError(problem.status)
        return float(problem.value)
    right = fit(1.)
    # The fixed-fiber value is concave in the mixing weight by convexity of
    # the perspective of the nominal fiber and concavity of g.
    opt = minimize_scalar(lambda x: -fit(x), bounds=(0,1), method="bounded",
                          options={"xatol": 5e-7})
    return max(-opt.fun, fit(0.), right), right, opt.x

if __name__ == "__main__":
    print("Double precision. No global numeric enclosure of these heights.")
    for i in [0,1]:
        B, H, comp = contact_data(i)
        with warnings.catch_warnings(record=True) as warn:
            left, right, weight = solve_height(i,H,comp)
        print(f"label {i+1}, c={np.sqrt(B):.10f}, left={left:.8f}, "
              f"right={right:.8f}, nominal mixture weight={weight:.5f}, "
              f"solver warnings={len(warn)}")


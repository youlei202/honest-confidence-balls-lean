"""Independent check of two formulas in ../proofs/item3_fixed_probability.tex (Proposition F1 preamble, Corollary F2):
(a) the closed form J_{tau,f}(H_i^0(B)) = (1/2){B(u-v0) - tau log(1+Bu/tau) + tau log(1+Bv0/tau)}, against a direct
    minimisation over the competing length of the radial rate N (supplement lb:radial), tau = 1 and tau = 0.6;
(b) the switching lengths c = sqrt(B-hat_i) for the worked covariance (claimed 1.6361619930, 1.5121595261);
(c) the right-hand caps q_1(1) s_i with s_1 = 49/410, s_2 = 1/6 (claimed < .752 for i = 2; 4.51/6).
Written from the formulas, without reading or running the scripts in ../proofs/."""
import numpy as np
from scipy import optimize
G = np.array([[1, .05, 0], [.05, .125, .025], [0, .025, .2]])
D = np.array([[-1, -1], [1, 0], [0, 1.]])
C = D.T @ G @ D; A = np.linalg.inv(C)
def Av(x, v):
    u = 2*x/(v + np.sqrt(v*v + 4*x*x)); return x*u + (v/2)*np.log(1 - u*u)
def N(H, b, j, v):
    W = (np.trace(A @ H) - 2*v - v*np.log(np.linalg.det(H)/np.linalg.det(C)/v**2))/2
    z = A[:, j] @ H @ A[:, j]
    return W + b*A[j, j]/2 - Av(np.sqrt(b*z), v)
def J(H, j, v):
    r = optimize.minimize_scalar(lambda b: N(H, b, j, v), bounds=(0, 200), method='bounded', options={'xatol': 1e-12})
    return min(r.fun, N(H, 0.0, j, v)), r.x
for v in (1.0, 0.6):
    print(f"tau = {v}")
    for i in (1, 2):
        jf, ji = 2 - i, i - 1          # 0-based: biased column on the nominal face, biased column on the competitor
        u, v0 = A[jf, jf], A[ji, jf]**2/A[ji, ji]
        closed = lambda B: (B*(u - v0) - v*np.log(1 + B*u/v) + v*np.log(1 + B*v0/v))/2
        worst = 0
        for B in (0.3, 1.0, 2.5, 4.0, 7.0):
            H = v*C + B*np.outer(np.eye(2)[jf], np.eye(2)[jf])
            num, barg = J(H, ji, v)
            worst = max(worst, abs(num - closed(B)), abs(barg - B*(A[ji, jf]/A[ji, ji])**2))
        Bh = optimize.brentq(lambda B: closed(B) - 1, 1e-6, 100, xtol=1e-15)
        print(f"   label {i}: max |direct - closed form| and |argmin - B(A_if/A_ii)^2| over 5 lengths = {worst:.2e};  switch c = sqrt(B-hat) = {np.sqrt(Bh):.10f}")
phi = lambda x: (x - 1 - np.log(x))/2
q1 = optimize.brentq(lambda x: phi(x) - 1, 1.5, 20)
s = 1/(np.ones(3) @ np.linalg.inv(G) @ np.ones(3))
def pair(i):
    Gp = G[np.ix_([0, i], [0, i])]; return 1/(np.ones(2) @ np.linalg.inv(Gp) @ np.ones(2))
print(f"q_1(1) = {q1:.6f} (phi(4.51) = {phi(4.51):.6f});  s = {s:.8f} (191/2235 = {191/2235:.8f});  s_1 = {pair(1):.8f} (49/410 = {49/410:.8f});  s_2 = {pair(2):.8f}")
print(f"right caps q_1(1) s_i: {q1*pair(1):.6f}, {q1*pair(2):.6f};  claimed left witnesses > .85825, .90468; floating right heights .524885, .719569")

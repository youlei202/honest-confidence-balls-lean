# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "cvxpy>=1.6", "clarabel", "matplotlib"]
# ///
"""Check the all-bias constants by independent scalar and matrix computations."""

import argparse
from math import log1p, sqrt
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy.optimize import brentq

from auxiliary_confidence_balls import (
    _face_upper, _fiber_weights, _pivot_cutoff, correlated_study_ball,
    many_study_ball, two_study_ball,
)


def upper_radial_root(tau, bias):
    """Upper chi-square rate-one quantile, in units of L."""
    def equation(step):
        return tau * (step - log1p(step)) + bias * step**2 - 2

    hi = 1.0
    while equation(hi) < 0:
        hi *= 2
    step = brentq(equation, 0, hi, xtol=2e-15)
    return tau * (1 + step) + bias * (1 + step)**2


def norm_profile(tau, bias):
    """Two equal-precision measurements; bias = n||b||^2/L."""
    upper = upper_radial_root(tau, 0)
    if np.isinf(bias):
        return upper
    t = 2 * upper_radial_root(tau, bias / 2)
    g0 = tau * (1 - tau / t)

    def cost(g):
        def stationarity(weight):
            return g * weight / (1 - weight) + t * weight * (1 - weight) - tau

        weight = brentq(stationarity, 0, 0.5, xtol=2e-15)
        y = g + t * (1 - weight)**2
        cross = g - t * weight * (1 - weight)
        shift = g * t / (tau * y) - 1
        return (tau * (shift - log1p(shift)) + cross**2 / y) / 2

    return brentq(lambda g: cost(g) - 1, g0, upper * (1 + 1e-13), xtol=2e-13)


def central_cost(gram, tau, covariance):
    m = covariance.shape[0]
    normalizer = np.linalg.slogdet(covariance)[1] + m * np.log(tau)
    return (cp.trace(np.linalg.inv(covariance) @ gram) - m * tau
            - tau * (cp.log_det(gram) - normalizer)) / 2


def configuration_sdp(covariance, bias_gram, tau=1.0):
    """All-bias critical regime, scalar anchor, whitened diagnostic covariance."""
    k = bias_gram.shape[0]
    m = k + 1
    assert np.allclose(covariance[1:, 1:], np.eye(k))
    observed = cp.Variable((m, m), symmetric=True)
    central = cp.Variable((m, m), symmetric=True)
    height = cp.Variable()
    hypograph = np.zeros((m, m))
    hypograph[0, 0] = 1
    constraints = [
        observed - central >> 0,
        observed - height * hypograph >> 0,
        central_cost(central, tau, covariance)
        + (observed[0, 0] - central[0, 0]) / (2 * covariance[0, 0]) <= 1,
    ]
    diagnostic = observed[1:, 1:]
    eigenvalues, vectors = np.linalg.eigh(bias_gram)
    assert eigenvalues.min() >= -1e-10
    positive = eigenvalues > 1e-12
    if not np.any(positive):
        constraints.append(central_cost(diagnostic, tau, np.eye(k)) <= 1)
    else:
        factor = np.sqrt(eigenvalues[positive])[:, None] * vectors[:, positive].T
        central_d = cp.Variable((k, k), symmetric=True)
        cross = cp.Variable((k, factor.shape[0]))
        constraints.append(cp.bmat([[diagnostic - central_d, cross],
                                    [cross.T, np.eye(factor.shape[0])]]) >> 0)
        noise = cp.trace(diagnostic - central_d) + np.trace(bias_gram) - 2 * cp.trace(cross @ factor)
        constraints.append(central_cost(central_d, tau, np.eye(k)) + noise / 2 <= 1)

    problem = cp.Problem(cp.Maximize(height), constraints)
    value = problem.solve(solver="CLARABEL", tol_gap_rel=5e-9, tol_gap_abs=5e-9,
                          tol_feas=5e-9, max_iter=500)
    if problem.status not in {cp.OPTIMAL, cp.OPTIMAL_INACCURATE}:
        raise RuntimeError(f"Configuration program returned {problem.status}")
    return value


def positive_root(matrix):
    eigenvalues, vectors = np.linalg.eigh(matrix)
    return (vectors * np.sqrt(np.maximum(eigenvalues, 0))) @ vectors.T


def check_nominal_dual():
    tau = 1.4
    observed = np.array([[2.5, .45], [.45, 1.1]])
    for bias in (np.array([[.9, -.6], [-.6, .4]]), np.diag([0., 0.]),
                 np.array([[1.1, -.4], [-.4, .7]])):
        root_h = positive_root(observed)
        identity = np.eye(2)
        q = 2 * root_h @ np.linalg.solve(
            tau * identity + positive_root(tau**2 * identity + 4 * root_h @ bias @ root_h), root_h
        )
        assert np.allclose(tau * q + q @ bias @ q, observed)
        tilt = (identity - np.linalg.inv(q)) / 2
        dual = (np.trace(tilt @ observed) + tau * np.linalg.slogdet(identity - 2*tilt)[1] / 2
                - np.trace(bias @ tilt @ q))
        central = cp.Variable((2, 2), symmetric=True)
        cross = cp.Variable((2, 2))
        factor = positive_root(bias)
        noise = cp.trace(observed - central) + np.trace(bias) - 2 * cp.trace(cross @ factor)
        objective = central_cost(central, tau, identity) + noise / 2
        domain = cp.bmat([[observed-central, cross], [cross.T, identity]]) >> 0
        problem = cp.Problem(cp.Minimize(objective), [domain])
        primal = problem.solve(solver="CLARABEL", tol_gap_rel=1e-9, tol_gap_abs=1e-9)
        assert abs(primal - dual) < 3e-7
    print("Noncentral diagnostic cost: spectral dual agrees with the independent Gram program.")


def check_low_dimension():
    gamma = np.array([[1, 1/20, 0], [1/20, 1/8, 1/40], [0, 1/40, 1/5]])
    h = gamma[:, 0] / sqrt(gamma[0, 0])
    first = np.array([h[0], h[0], -h[0]+2*h[2]])
    second = first - 2*h
    assert np.isclose(second[0], second[2])
    z = (first + second) / 2
    assert np.isclose(h @ np.linalg.solve(gamma, h), 1)
    intervals = []
    for indices in ([0, 1], [0, 2]):
        precision = np.linalg.inv(gamma[np.ix_(indices, indices)])
        c = precision.sum()
        center = np.sum(precision @ z[indices]) / c
        residual = z[indices] - center
        radius = sqrt((1 - residual @ precision @ residual) / c)
        intervals.append((center - radius, center + radius))
    union_radius = (max(b for _, b in intervals) - min(a for a, _ in intervals)) / 2
    assert np.isclose(union_radius, sqrt(gamma[0, 0]))
    print(f"Disjoint possible valid labels: low-dimensional union radius {union_radius:.8f}.")


def high_dim_coefficients(p):
    return ((1 + p) / (2 + p),
            4 * sqrt(1 + p) / (2 + p)**2 + 2 * sqrt(p*p + 2*p + 2) / (2 + p))


def make_figure(path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, panels = plt.subplots(1, 2, figsize=(8.6, 3.35), layout="constrained")
    dense, many = panels
    blue, red, grey = "#225a81", "#a33b2c", "#555555"
    magnitude = np.linspace(0, 8, 151)
    trusted = norm_profile(1, np.inf)
    profile = [sqrt(norm_profile(1, r*r) / trusted) for r in magnitude]
    dense.plot(magnitude, profile, color=blue, lw=2, label="Unrestricted directions")
    dense.axhline(profile[0], color=red, ls="--", label="Sparse bias")
    dense.axhline(1, color=grey, lw=1, ls=":", label="Trusted study alone")
    dense.set(xlabel=r"Bias magnitude $\|b\|\sqrt{n/L}$", ylabel="Radius / trusted radius",
              title=r"One auxiliary, $d/L\to1$", xlim=(0, 8), ylim=(0.944, 1.004))
    dense.legend(frameon=False, loc="center right", fontsize=8)
    strength = np.linspace(0, 8, 151)
    for cosine, style, color, label in [(1, "-", blue, "Parallel"), (0, "-.", grey, "Orthogonal"),
                                        (-1, "--", red, "Opposite")]:
        shift = strength * (1 + cosine)
        many.plot(strength, (1 + shift) / (3 + shift), color=color, ls=style,
                  lw=2, label=label)
    many.set(xlabel=r"Squared bias per coordinate $n\|b_i\|^2/d$", ylabel=r"Squared radius / $(d/n)$",
             title=r"Two auxiliaries, $d/L\to\infty$", xlim=(0, 8), ylim=(.295, 1))
    many.legend(frameon=False, fontsize=8)
    for axis in panels:
        axis.spines[["top", "right"]].set_visible(False)
        axis.grid(axis="y", color="#e5e5e5", lw=.65)
        axis.set_axisbelow(True)
    fig.savefig(path, bbox_inches="tight")
    plt.close(fig)


def check_data_rules():
    d, level = 400, 40.
    phase = np.arange(d) * (2*np.pi/d)
    first, second = np.sin(phase), np.cos(phase)
    base = two_study_ball(first, second, n=1, log_failure=level)
    shift = np.linspace(-2, 1, d)
    moved = two_study_ball(first+shift, second+shift, n=1, log_failure=level)
    assert np.isclose(base.radius, moved.radius, atol=1e-5)
    assert np.allclose(moved.center, base.center+shift, atol=2e-5)
    assert np.linalg.norm(base.center-first) > .01
    print(f"Two-study data rule: d={d}, L={level:g}, reported radius {base.radius:.5f}.")
    rng = np.random.default_rng(20261205)
    z = rng.normal(size=(30000, 3))
    gamma = np.eye(3)
    fused = many_study_ball(z, gamma, n=1, log_failure=8)
    shifted = many_study_ball(z + 4, gamma, n=1, log_failure=8)
    assert np.isclose(fused.radius, shifted.radius)
    assert np.allclose(shifted.center, fused.center+4)
    assert np.linalg.norm(fused.center) < fused.radius < np.sqrt(len(z))
    print(f"Three-study data rule: d={len(z)}, L=8, reported radius {fused.radius:.5f}.")
    one = many_study_ball(z[:5, :1], gamma[:1, :1], n=1, log_failure=8)
    assert np.array_equal(one.center, z[:5, 0]) and one.radius > 0


def check_observed_multisource():
    gamma = np.array([[1, .05, 0], [.05, .125, .025], [0, .025, .2]])
    dmap = np.array([[-1., -1.], [1., 0.], [0., 1.]])
    diagnostic = dmap.T @ gamma @ dmap
    penalties = []
    for indices in ([0, 1], [0, 2]):
        penalty = np.zeros_like(gamma)
        penalty[np.ix_(indices, indices)] = np.linalg.inv(gamma[np.ix_(indices, indices)])
        penalties.append((penalty, 1.))
    weights = _fiber_weights(gamma, dmap, diagnostic, penalties, 1.)
    assert np.isclose(weights.sum(), 1)
    for penalty, cutoff in penalties:
        upper = _face_upper(gamma, dmap, diagnostic, weights, penalty, cutoff, 1.)
        s = cp.Variable((3, 3), symmetric=True)
        t = cp.Variable((3, 3), symmetric=True)
        constraints = [s-t >> 0, dmap.T @ s @ dmap == diagnostic,
                       central_cost(t, 1., gamma) + cp.trace(penalty @ (s-t))/2 <= cutoff]
        primal = cp.Problem(cp.Maximize(cp.trace(np.outer(weights, weights) @ s)), constraints)
        value = primal.solve(solver="CLARABEL", tol_gap_rel=1e-9, tol_gap_abs=1e-9)
        assert abs(upper-value) < 3e-6
    for level in (300., 30000., 3000000.):
        cutoff = _pivot_cutoff(int(level)-6, 6, 3, 2, level, level+9*np.log(2))
        assert cutoff > 1
    assert cutoff < 1.01
    rng = np.random.default_rng(42)
    z = rng.normal(size=(200, 3)) @ np.linalg.cholesky(gamma).T
    faces = [{0, 1}, {0, 2}]
    reported = correlated_study_ball(z, gamma, 1, 100, faces)
    perm = [0, 2, 1]
    moved = correlated_study_ball(z[:, perm]+1, gamma[np.ix_(perm, perm)], 1, 100, faces)
    assert np.isclose(reported.radius, moved.radius, rtol=2e-5)
    assert np.max(np.abs(reported.center + 1 - moved.center)) < 4e-4
    assert np.linalg.norm(reported.center-z[:, 0]) > 1
    print(f"Unknown-label data rule: checked both fixed-weight dual bounds, radius {reported.radius:.5f}.")


def run():
    check_observed_multisource()
    check_data_rules()
    check_nominal_dual()
    check_low_dimension()
    gamma = np.array([[1, -1 / sqrt(2)], [-1 / sqrt(2), 1]])
    trusted = upper_radial_root(1, 0)
    print("B     critical squared constant     radius/trusted    |scalar - matrix|")
    last = -np.inf
    for bias in (0, .25, 1, 4, 16, 100):
        sharp = norm_profile(1, bias)
        matrix = configuration_sdp(gamma, np.array([[bias / 2]]))
        print(f"{bias:5g} {sharp:23.8f} {sqrt(sharp/trusted):18.6f} {abs(sharp-matrix):17.2g}")
        assert sharp > last and sharp < trusted and abs(sharp - matrix) < 7e-6
        last = sharp
    assert .952564 < sqrt(norm_profile(1, 0) / trusted) < .952566
    for tau in (.5, 1, 4):
        b = 2e5
        tail = b * (upper_radial_root(tau, 0) - norm_profile(tau, b))
        assert abs(tail / (tau * upper_radial_root(tau, 0)) - 1) < .012

    gamma = np.array([[1, -.6, .4], [-.6, 1, 0], [.4, 0, 1]])
    rotation = np.array([[.8, -.6], [.6, .8]])
    action = np.eye(3)
    action[1:, 1:] = rotation
    reduced = configuration_sdp(gamma[:2, :2], np.array([[1.0]]))
    print(f"\nTwo diagnostics; limit after deleting the second = {reduced:.8f}")
    previous = -np.inf
    for b in (0, 1, 8, 64, 250):
        gram = np.diag([1., b])
        full = configuration_sdp(gamma, gram)
        rotated = configuration_sdp(action.T @ gamma @ action, rotation.T @ gram @ rotation)
        print(f"second Gram eigenvalue {b:3g}, full {full:.8f}, deletion gap {reduced-full:.8f}")
        assert previous - 2e-6 <= full <= reduced + 2e-6
        assert abs(full - rotated) < 2e-5
        previous = full
    assert 0 < reduced - previous < .03

    print("\nCritical profile expansion at large tau, error in second coefficient")
    for p in (0, .5, 2, 10):
        leading, coefficient = high_dim_coefficients(p)
        errors = [(norm_profile(tau, tau * p) - tau * leading) / sqrt(tau) - coefficient
                  for tau in (100, 1e4, 1e6)]
        print(f"p={p:4g}, c(p)={coefficient:.8f}, errors " + " ".join(f"{e:.5g}" for e in errors))
        assert abs(errors[-1]) < .008 and abs(errors[-1]) < abs(errors[0]) / 40

    for cosine in (-1, 0, 1):
        p = 2
        gram = np.zeros((3, 3))
        gram[1:, 1:] = p * np.array([[1., cosine], [cosine, 1.]])
        exact = 1 / np.sum(np.linalg.solve(np.eye(3) + gram, np.ones(3)))
        assert np.isclose(exact, (1 + p * (1 + cosine)) / (3 + p * (1 + cosine)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", type=Path, help="write the two-panel paper figure")
    args = parser.parse_args()
    run()
    if args.figure:
        make_figure(args.figure)

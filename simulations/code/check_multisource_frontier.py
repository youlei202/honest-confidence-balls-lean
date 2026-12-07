# /// script
# requires-python = ">=3.10"
# dependencies = ["cvxpy>=1.6", "numpy", "scipy", "clarabel"]
# ///
"""Compute the several-study squared radius in multisource-frontier.tex.

Run the included three-study example with
    uv run check_multisource_frontier.py

For a different fixed design, pass --model design.json. The JSON object
contains gamma (a covariance matrix), tau, faces (lists of study indices),
and nominal (a list of faces on which to compute the reported width).
Index zero is the trusted study. An optional cutoff field sets T_*.

All bounds printed use floating-point convex solves. The outer search error
bounds assume exact solutions of the fixed-proportion convex subproblems.
"""
import argparse
import heapq
import json
from itertools import combinations
from math import ceil, log
from pathlib import Path
import warnings

import cvxpy as cp
import numpy as np
from scipy.optimize import brentq


EXAMPLE = {
    "gamma": [[1, 1 / 20, 0], [1 / 20, 1 / 8, 1 / 40], [0, 1 / 40, 1 / 5]],
    "tau": 1,
    "faces": [[0, 1], [0, 2]],
    "nominal": [[0, 1], [0, 2], [0, 1, 2]],
    "cutoff": 4,
}


def upper_chi_root(tau, cost):
    def residual(q):
        return (q - tau - tau * log(q / tau)) / 2 - cost

    high = 2 * tau
    while residual(high) < 0:
        high *= 2
    return brentq(residual, tau, high)


def profile_constraints(gram, covariance, clean, tau):
    """Epigraph at level one of the profiled noncentral Wishart cost."""
    k = len(covariance)
    clean = list(clean)
    central = gram if len(clean) == k else cp.Variable((k, k), symmetric=True)
    constant = -k * tau + tau * (np.linalg.slogdet(covariance)[1] + k * log(tau))
    cost = (cp.trace(np.linalg.inv(covariance) @ central)
            - tau * cp.log_det(central) + constant) / 2
    constraints = []
    if len(clean) < k:
        residual = gram - central
        constraints.append(residual >> 0)
        if clean:
            sub = np.ix_(clean, clean)
            cost += cp.trace(np.linalg.inv(covariance[sub]) @ residual[sub]) / 2
    return constraints + [cost <= 1]


def mixture_solver(covariance, tau, nominal, active_faces, cutoff):
    """Return a callable fixed-proportion conic solve on retained local indices."""
    k = len(covariance)
    differences = np.vstack((-np.ones((1, k - 1)), np.eye(k - 1)))
    contrast_cov = differences.T @ covariance @ differences
    diagnostic = cp.Variable((k - 1, k - 1), symmetric=True)
    clean_differences = [j - 1 for j in nominal if j != 0]
    constraints = profile_constraints(diagnostic, contrast_cov, clean_differences, tau)
    constraints.append(cp.diag(diagnostic) <= cutoff**2)

    proportions = cp.Parameter(len(active_faces), nonneg=True)
    mixture = cp.Constant(np.zeros((k, k)))
    for index, face in enumerate(active_faces):
        gram = cp.Variable((k, k), symmetric=True)
        constraints += profile_constraints(gram, covariance, face, tau)
        constraints.append(differences.T @ gram @ differences == diagnostic)
        mixture += proportions[index] * gram
    value = cp.Variable()
    constraints.append(mixture - value * np.ones((k, k)) >> 0)
    problem = cp.Problem(cp.Maximize(value), constraints)

    def evaluate(weights):
        proportions.value = np.asarray(weights, dtype=float)
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", message="Solution may be inaccurate", category=UserWarning)
            optimum = problem.solve(
                solver="CLARABEL", tol_gap_abs=3e-9, tol_gap_rel=3e-9, tol_feas=3e-9
            )
        if problem.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
            raise RuntimeError(f"Conic solve failed with status {problem.status}")
        violation = max(float(np.max(c.violation())) for c in constraints)
        if not np.isfinite(optimum) or not np.isfinite(violation) or violation > 2e-6:
            raise RuntimeError(f"Conic solution failed its primal check ({violation:g})")
        return float(optimum)

    return evaluate


def two_face_search(evaluate, tolerance):
    """Enclose the maximum by bisecting the weight of the first face."""
    queue = []
    lower = -np.inf
    best_weight = 0.0
    evaluations = 0

    def add_interval(left, right):
        nonlocal lower, best_weight, evaluations
        multiplier = 1 + right - left
        weight = right / multiplier
        value = evaluate([weight, 1 - weight])
        evaluations += 1
        if value > lower:
            lower, best_weight = value, weight
        heapq.heappush(queue, (-multiplier * value, left, right))

    add_interval(0.0, 1.0)
    while -queue[0][0] - lower > tolerance:
        _, left, right = heapq.heappop(queue)
        middle = (left + right) / 2
        add_interval(left, middle)
        add_interval(middle, right)
    return lower, -queue[0][0], (best_weight, 1 - best_weight), evaluations


def simplex_grid(face_count, denominator):
    """Enumerate positive compositions. Shorter lists cover simplex boundaries."""
    for total in range(denominator, denominator + face_count + 1):
        for cuts in combinations(range(1, total), face_count - 1):
            points = (0,) + cuts + (total,)
            yield tuple((y - x) / total for x, y in zip(points, points[1:]))


def frontier(covariance, tau, catalogue, nominal, cutoff, tolerance, grid_size):
    """Enumerate retained sets and mixtures, returning search bounds and optimizer."""
    full = set(range(len(covariance)))
    lower, upper = -np.inf, -np.inf
    optimizer = None
    evaluations = 0
    for extra_size in range(len(full - nominal) + 1):
        for extra in combinations(sorted(full - nominal), extra_size):
            retained = sorted(nominal.union(extra))
            k = len(retained)
            if k == 1:
                value = covariance[0, 0] * upper_chi_root(tau, 1)
                if value > lower:
                    lower, optimizer = value, (retained, [(0,)], (1.0,))
                upper = max(upper, value)
                continue
            eligible = [face for face in catalogue if face.issubset(retained)]
            local_nominal = [retained.index(j) for j in sorted(nominal)]
            subcov = covariance[np.ix_(retained, retained)]
            for count in range(1, min(len(eligible), k) + 1):
                for faces in combinations(eligible, count):
                    local_faces = [[retained.index(j) for j in sorted(face)] for face in faces]
                    evaluate = mixture_solver(subcov, tau, local_nominal, local_faces, cutoff)
                    if count == 1:
                        weights = (1.0,)
                        low = high = evaluate(weights)
                        calls = 1
                    elif count == 2:
                        low, high, weights, calls = two_face_search(evaluate, tolerance)
                    else:
                        low, weights, calls = -np.inf, (), 0
                        for grid_point in simplex_grid(count, grid_size):
                            result = evaluate(grid_point)
                            calls += 1
                            if result > low:
                                low, weights = result, grid_point
                        high = (1 + count / grid_size) * low
                    evaluations += calls
                    upper = max(upper, high)
                    if low > lower:
                        lower = low
                        optimizer = (retained, [tuple(sorted(face)) for face in faces], weights)
    trusted = covariance[0, 0] * upper_chi_root(tau, 1)
    if lower > trusted + 2e-6 * max(1.0, trusted):
        raise RuntimeError("Computed lower value exceeds the exact trusted upper bound")
    return min(lower, trusted), min(upper, trusted), optimizer, evaluations


def run(model, tolerance, grid_size):
    covariance = np.asarray(model["gamma"], dtype=float)
    tau = float(model["tau"])
    if covariance.ndim != 2 or covariance.shape[0] != covariance.shape[1]:
        raise ValueError("gamma must be square")
    if not np.allclose(covariance, covariance.T) or not np.isfinite(covariance).all():
        raise ValueError("gamma must be finite and symmetric")
    np.linalg.cholesky(covariance)
    if not np.isfinite(tau) or tau <= 0 or not np.isfinite(tolerance) or tolerance <= 0 or grid_size < 1:
        raise ValueError("tau, tolerance and the grid denominator must be positive")
    full = set(range(len(covariance)))
    catalogue = list(dict.fromkeys(frozenset(f) for f in model["faces"]))
    nominal_faces = [frozenset(f) for f in model["nominal"]]
    if not catalogue or any(0 not in f or not f <= full for f in catalogue):
        raise ValueError("every allowed face must include the anchor and valid study indices")
    if any(not f <= full or not any(a <= f for a in catalogue) for f in nominal_faces):
        raise ValueError("every nominal face must contain an allowed face")
    contrast_variances = np.diag(covariance)[1:] + covariance[0, 0] - 2 * covariance[0, 1:]
    minimum = np.sqrt(upper_chi_root(tau, 3) * max(contrast_variances, default=0))
    cutoff = float(model.get("cutoff", max(1.0, ceil(minimum + 0.25))))
    if not np.isfinite(cutoff) or cutoff <= minimum:
        raise ValueError(f"cutoff must exceed {minimum:g}")

    q = upper_chi_root(tau, 1)
    for nominal in nominal_faces:
        indices = sorted(nominal)
        variance = 1 / np.linalg.inv(covariance[np.ix_(indices, indices)]).sum()
        low, high, optimizer, calls = frontier(
            covariance, tau, catalogue, nominal, cutoff, tolerance, grid_size
        )
        retained, faces, weights = optimizer
        print(f"J={indices}   search=[{low:.6f}, {high:.6f}]   revealed={q*variance:.6f}")
        print(f"  retained={retained}  faces={faces}  weights="
              f"{np.round(weights, 6).tolist()}  convex solves={calls}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", type=Path, help="JSON configuration; default is the paper example")
    parser.add_argument("--tolerance", type=float, default=0.00015,
                        help="absolute outer search tolerance for two active faces")
    parser.add_argument("--grid-size", type=int, default=12,
                        help="base denominator N for three or more faces (factor at most 1+b/N)")
    args = parser.parse_args()
    model = json.loads(args.model.read_text()) if args.model else EXAMPLE
    run(model, args.tolerance, args.grid_size)
    if args.model is None:
        gamma = np.asarray(model["gamma"])
        conditional_variance = 1 / np.linalg.inv(gamma)[0, 0]
        print(f"Analytic two-point lower bound on each single-label face: "
              f"2 * 191/195 = {2 * conditional_variance:.6f}")


if __name__ == "__main__":
    main()

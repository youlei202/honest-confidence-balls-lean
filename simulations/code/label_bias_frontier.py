# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "cvxpy>=1.6", "clarabel", "matplotlib"]
# ///
"""Exact-sphere radius with one trusted and two possibly biased Gaussian studies.

Run with uv run label_bias_frontier.py, optionally adding --figure PATH.
Numerical conic solves use floating point. The interval search bounds the
outer maximization conditional on the accuracy of the inner solves.
"""

import argparse
import warnings
from math import log, sqrt
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaln

from auxiliary_confidence_balls import (
    Ball,
    _chi_upper,
    _study_data,
    correlated_study_ball,
)
from check_all_bias_profiles import central_cost, configuration_sdp, norm_profile
from check_multisource_frontier import EXAMPLE, profile_constraints, upper_chi_root

DIFFERENCES = np.array([[-1.0, -1.0], [1.0, 0.0], [0.0, 1.0]])


def _solve(problem):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Solution may be inaccurate")
        value = problem.solve(
            solver="CLARABEL",
            tol_gap_rel=3e-9,
            tol_gap_abs=3e-9,
            tol_feas=3e-9,
            max_iter=500,
        )
    if problem.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        raise ArithmeticError(f"Conic program status: {problem.status}")
    return float(value)


def _nominal_constraints(H, B, C, valid, tau):
    free = 2 - valid
    inverse = np.linalg.inv(C)
    T = cp.Variable((2, 2), symmetric=True)
    cross = cp.Variable((2, 1))
    joint = cp.bmat([[H - T, cross], [cross.T, cp.reshape(B, (1, 1), order="C")]])
    cost = (
        central_cost(T, tau, C)
        + (
            cp.trace(inverse @ (H - T))
            + inverse[free, free] * B
            - 2 * (inverse[free] @ cross)[0]
        )
        / 2
    )
    return [joint >> 0, cost <= 1]


def nominal_cost(H, B, C, valid, tau):
    """Fixed-length diagnostic rate for one or more positive definite Grams."""
    inverse = np.linalg.inv(C)
    free = 2 - valid
    direction = inverse[:, free]
    z = np.einsum("i,...ij,j->...", direction, H, direction)
    root = np.sqrt(tau * tau + 4 * B * z)
    # x*t=(root-tau)/2 and 1-t*t=2*tau/(root+tau).
    angular = 2 * B * z / (root + tau) + (tau / 2) * np.log(2 * tau / (root + tau))
    central = (
        np.einsum("ij,...ji->...", inverse, H)
        - 2 * tau
        - tau * (np.linalg.slogdet(H)[1] - np.linalg.slogdet(C)[1] - 2 * log(tau))
    ) / 2
    return central + B * inverse[free, free] / 2 - angular


def contact(gamma, valid, tau=1.0):
    if valid not in (1, 2) or not np.isfinite(tau) or tau <= 0:
        raise ValueError("valid must be 1 or 2 and tau must be positive")
    C = DIFFERENCES.T @ gamma @ DIFFERENCES
    H = cp.Variable((2, 2), symmetric=True)
    B = cp.Variable(nonneg=True)
    constraints = _nominal_constraints(H, B, C, valid, tau)
    constraints += profile_constraints(H, C, [2 - valid], tau)
    _solve(cp.Problem(cp.Maximize(B), constraints))
    if abs(nominal_cost(H.value, B.value, C, valid, tau) - 1) > 2e-5:
        raise ArithmeticError("Nominal contact constraint failed its numerical check")
    return float(B.value), H.value


def _pair_transform(gamma, valid):
    clean = [0, valid]
    sub = gamma[np.ix_(clean, clean)]
    weights = np.linalg.solve(sub, np.ones(2))
    weights /= weights.sum()
    trusted = np.zeros(3)
    trusted[clean] = weights
    ancillary = DIFFERENCES[:, valid - 1]
    other = DIFFERENCES[:, 2 - valid]
    diagnostic = other - ancillary * (
        (ancillary @ gamma @ other) / (ancillary @ gamma @ ancillary)
    )
    return trusted, diagnostic


def revealed_value(gamma, valid, B, tau=1.0):
    trusted, diagnostic = _pair_transform(gamma, valid)
    s = trusted @ gamma @ trusted
    variance = diagnostic @ gamma @ diagnostic
    k = (trusted @ gamma @ diagnostic) / sqrt(variance)
    return configuration_sdp(
        np.array([[s, k], [k, 1.0]]), np.array([[B / variance]]), tau
    )


def _contact_lift(H, gamma, valid, tau):
    """Typical full Gram on the competing face at its marginal cost boundary."""
    C = DIFFERENCES.T @ gamma @ DIFFERENCES
    inverse = np.linalg.inv(C)
    free = valid - 1
    h = inverse[free, free]
    z = (inverse @ H @ inverse)[free, free]
    B = max(0.0, (z - tau * h) / (h * h))
    alignment = 2 * B / (tau + sqrt(tau * tau + 4 * B * z))
    a = np.linalg.solve(gamma, np.ones(3))
    s = 1 / a.sum()
    a *= s
    cross = a[free + 1] * alignment * (inverse @ H)[free]
    gram = np.block(
        [
            [np.array([[s * tau + a[free + 1] ** 2 * B]]), cross[None, :]],
            [cross[:, None], H],
        ]
    )
    back = np.linalg.inv(np.column_stack((a, DIFFERENCES)))
    return back.T @ gram @ back


class MixedProgram:
    """Joint Gram program at fixed mixture weight; reuses the conic problem."""

    def __init__(self, gamma, valid, tau, *, no_nominal=False, contact_gram=None):
        self.H = cp.Variable((2, 2), symmetric=True)
        self.B = cp.Parameter(nonneg=True)
        self.p = cp.Parameter(nonneg=True)
        C = DIFFERENCES.T @ gamma @ DIFFERENCES
        constraints = []
        if contact_gram is not None:
            constraints.append(self.H == contact_gram)
        elif not no_nominal:
            constraints += _nominal_constraints(self.H, self.B, C, valid, tau)
        grams = []
        for label in (1, 2):
            if contact_gram is not None and label != valid:
                grams.append(_contact_lift(contact_gram, gamma, valid, tau))
                continue
            S = cp.Variable((3, 3), symmetric=True)
            grams.append(S)
            constraints += profile_constraints(S, gamma, [0, label], tau)
            constraints += [DIFFERENCES.T @ S @ DIFFERENCES == self.H]
        height = cp.Variable()
        mixture = self.p * grams[0] + (1 - self.p) * grams[1]
        constraints += [mixture - height * np.ones((3, 3)) >> 0]
        self.problem = cp.Problem(cp.Maximize(height), constraints)
        self.curvature = 4 * gamma[0, 0] * upper_chi_root(tau, 1)

    def maximum(self, B, tolerance=0.0002, *, solve=_solve):
        self.B.value = B
        evaluated = {}

        def at(p):
            if p not in evaluated:
                self.p.value = p
                evaluated[p] = (solve(self.problem), self.H.value.copy())
            return evaluated[p][0]

        intervals = [(0.0, 1.0)]
        at(0.0)
        at(1.0)
        while True:
            best = max(evaluated, key=lambda p: evaluated[p][0])
            upper, chosen = max(
                (max(at(a), at(b)) + self.curvature * (b - a) ** 2 / 4, j)
                for j, (a, b) in enumerate(intervals)
            )
            if upper - at(best) <= tolerance:
                return at(best), upper, evaluated[best][1]
            a, b = intervals.pop(chosen)
            mid = (a + b) / 2
            at(mid)
            intervals.extend(((a, mid), (mid, b)))


def _reject_competitor(H, contact_gram, gamma, valid, d, L, budget):
    C = DIFFERENCES.T @ gamma @ DIFFERENCES
    inverse = np.linalg.inv(C)
    free = valid - 1
    col = inverse[:, free]
    z = col @ contact_gram @ col
    tau = d / L
    tilt = (
        inverse
        - tau * np.linalg.inv(contact_gram)
        - max(0.0, 1 - tau * inverse[free, free] / z)
        * np.outer(col, col)
        / inverse[free, free]
    ) / 2
    chol = np.linalg.cholesky(C)
    direction = np.linalg.solve(chol, np.eye(2)[:, free])
    K = chol.T @ tilt @ chol
    # Recalibrate the actual rounded tilt against the entire competing face.
    for step in (0.0, 1e-10, 1e-8, 1e-6, 1e-4):
        repaired = K - step * np.eye(2)
        eigen, basis = np.linalg.eigh(repaired)
        if max(eigen) >= 0.5:
            continue
        tilted = eigen / (1 - 2 * eigen)
        if (basis.T @ direction) ** 2 @ tilted > -1e-13:
            continue
        log_moment = -tau * np.log1p(-2 * eigen).sum() / 2
        shape = (d - 1) / 2
        log_factor = 0.0
        if shape > 1 and max(abs(tilted)) > 0:
            log_factor = min(
                0.0,
                (shape - 1) * (log(shape - 1) - 1)
                - gammaln(shape)
                - log(2 * max(abs(tilted))),
            )
        threshold = log_moment + (budget + log_factor) / L
        return np.trace((tilt - step * inverse) @ H) >= threshold
    return False


def label_bias_ball(observations, covariance, n, log_failure):
    """One ball for both possible labels and all lengths. Rows are coordinates."""
    data, gamma = _study_data(observations, covariance, n, log_failure)
    d, m = data.shape
    if m != 3:
        raise ValueError("expected one trusted study followed by two auxiliaries")
    level = log_failure + log(12)
    noise_quantile = _chi_upper(d, level)
    reports = [Ball(data[:, 0].copy(), sqrt(gamma[0, 0] * noise_quantile / n))]
    with np.errstate(over="ignore", invalid="ignore"):
        differences = data[:, 1:] - data[:, [0]]
        H = (n / log_failure) * (differences.T @ differences)
    # Bounded physical biases eventually fit this growing range. At divergent
    # lengths the reliable pair alone already has the sharp limiting radius.
    C = DIFFERENCES.T @ gamma @ DIFFERENCES
    gram_scale = np.max(np.diag(C)) * max(1.0, d / log_failure)
    solve_fibers = np.isfinite(H).all() and np.max(np.abs(H)) / gram_scale <= max(
        1e6, log_failure
    )
    if solve_fibers:
        reports.append(
            correlated_study_ball(
                data, gamma, n, level, [{0, 1}, {0, 2}], retain_all=True
            )
        )
    if d < 16:
        return min(reports, key=lambda report: report.radius)
    for valid in (1, 2):
        other = 3 - valid
        variance = gamma[0, 0] + gamma[other, other] - 2 * gamma[0, other]
        threshold = sqrt(variance * noise_quantile / n)
        column = differences[:, other - 1]
        # An unbiased difference crosses this marginal threshold with probability
        # at most exp(-level). The coordinate comparison avoids squaring huge shifts.
        select = np.max(np.abs(column)) > threshold
        if not select:
            select = np.linalg.norm(column / threshold) > 1
        if not select and solve_fibers:
            try:
                _, h = contact(gamma, valid, d / log_failure)
                select = _reject_competitor(H, h, gamma, valid, d, log_failure, level)
            except (ArithmeticError, cp.error.SolverError, np.linalg.LinAlgError):
                select = False
        if select:
            t, e = _pair_transform(gamma, valid)
            design = np.column_stack((t, t + e))
            with np.errstate(over="ignore", invalid="ignore"):
                pair_center = data @ t
                pair_data = data @ design
            if np.isfinite(pair_center).all():
                reports.append(
                    Ball(pair_center, sqrt((t @ gamma @ t) * noise_quantile / n))
                )
            if solve_fibers and np.isfinite(pair_data).all():
                reports.append(
                    correlated_study_ball(
                        pair_data, design.T @ gamma @ design, n, level
                    )
                )
    return min(reports, key=lambda report: report.radius)


def _peak_interval(H, C, valid):
    inv = np.linalg.inv(C)
    f = 2 - valid
    center = max(0.0, ((inv @ H @ inv)[f, f] - inv[f, f]) / inv[f, f] ** 2)

    def error(B):
        return nominal_cost(H, B, C, valid, 1.0) - 1

    upper = max(1.0, 2 * center)
    while error(upper) < 0:
        upper *= 2
    lower = brentq(error, 0, center) if error(0) > 0 else 0.0
    return sqrt(lower), sqrt(brentq(error, center, upper))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", type=Path)
    args = parser.parse_args()
    gamma = np.asarray(EXAMPLE["gamma"])
    C = DIFFERENCES.T @ gamma @ DIFFERENCES
    free_program = MixedProgram(gamma, 1, 1.0, no_nominal=True)
    peak, upper, maximizing_H = free_program.maximum(0.0, 2e-7)
    print(f"Global peak search [{peak:.7f}, {upper:.7f}]")
    if args.figure:
        import matplotlib.pyplot as plt

        fig, (single, ax) = plt.subplots(
            1,
            2,
            figsize=(8.3, 3.35),
            layout="constrained",
            gridspec_kw={"width_ratios": [0.9, 1.4]},
        )
        lengths = np.linspace(0, 5, 65)
        single.plot(
            lengths, [norm_profile(1.0, c * c) for c in lengths], color="#343f81"
        )
        single.axhline(upper_chi_root(1.0, 1.0), color="#737373", ls=":", lw=1.2)
        single.text(
            0.1, 4.51, "Trusted study alone", color="#595959", va="bottom", fontsize=8
        )
        single.set(
            xlim=(0, 5),
            ylim=(4.05, 4.58),
            xlabel=r"Actual bias   $\sqrt{n/L}\,\|b\|$",
            ylabel=r"Optimal squared radius   $nR^2/L$",
            title="One auxiliary study",
        )
        single.spines[["top", "right"]].set_visible(False)
        inset = ax.inset_axes([0.72, 0.63, 0.25, 0.24])
        inset.axhline(100, color="#737373", ls=":", lw=0.9)
        inset.set(xlim=(0, 1.65), ylim=(99.0, 100.12))
        inset.set_xticks([0, 1.5], ["0", "1.5"])
        inset.set_yticks([99, 100], ["99%", "100%"])
        inset.tick_params(labelsize=6, pad=1, length=2)
        inset.set_xlabel(r"$c-c^*$", fontsize=7, labelpad=0)
        inset.set_title("After identification", fontsize=7, pad=3)
        inset.spines[["top", "right"]].set_visible(False)
    for valid, color in [(1, "#146d78"), (2, "#af542a")]:
        Bc, Hc = contact(gamma, valid)
        cstar = sqrt(Bc)
        interval = _peak_interval(maximizing_H, C, valid)
        program = MixedProgram(gamma, valid, 1.0)
        closed = MixedProgram(gamma, valid, 1.0, contact_gram=Hc).maximum(0.0)
        right = revealed_value(gamma, valid, Bc)
        print(
            f"Label {valid}: c*={cstar:.6f}, peak interval at numerical maximizer "
            f"{interval}, left={closed[0]:.6f}, right={right:.6f}"
        )
        assert closed[0] > 1.8 and right < 0.76
        assert program.maximum(0.0, 0.001)[0] < 1.01
        if args.figure:
            xs = np.unique(
                np.r_[
                    np.linspace(0, interval[0], 24),
                    interval,
                    np.linspace(interval[1], cstar - 0.0001, 19),
                ]
            )
            ys = [
                max(
                    revealed_value(gamma, valid, c * c),
                    program.maximum(c * c, 0.001)[0],
                )
                for c in xs
            ]
            right_x = np.linspace(cstar, 5, 35)
            right_y = [revealed_value(gamma, valid, c * c) for c in right_x]
            ax.plot(
                np.r_[xs, cstar],
                np.r_[ys, closed[0]],
                color=color,
                label=f"Registry {valid} reliable",
            )
            ax.plot(right_x, right_y, color=color)
            trusted, _ = _pair_transform(gamma, valid)
            pair_limit = upper_chi_root(1.0, 1) * (trusted @ gamma @ trusted)
            inset.plot(
                right_x - cstar,
                100 * np.asarray(right_y) / pair_limit,
                color=color,
                lw=1.1,
            )
            ax.plot(cstar, closed[0], "o", color=color, mfc="white", ms=5)
            ax.plot(cstar, right, "o", color=color, ms=4)
    if args.figure:
        ax.set(
            xlabel=r"Actual bias   $\sqrt{n/L}\,\|b\|$",
            xlim=(0, 5),
            ylim=(0.4, 2.3),
            title="Two auxiliaries, at least one reliable",
        )
        ax.spines[["top", "right"]].set_visible(False)
        ax.legend(
            frameon=False, loc="center right", bbox_to_anchor=(0.99, 0.41), fontsize=8
        )
        fig.savefig(args.figure)


if __name__ == "__main__":
    main()

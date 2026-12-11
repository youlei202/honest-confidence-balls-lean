# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "cvxpy>=1.6", "clarabel", "matplotlib"]
# ///
"""Diagnostic sublevel sets on the slice H12 = H*12 in the three-study example."""

import argparse
from pathlib import Path

import numpy as np
from scipy.optimize import root

from check_multisource_frontier import EXAMPLE
from label_bias_frontier import DIFFERENCES, contact, nominal_cost


def profiled_length(gram, precision, valid, tau):
    """Minimizing squared length on the given reliable label."""
    free = 2 - valid
    direction = precision[:, free]
    z = np.einsum("i,...ij,j->...", direction, gram, direction)
    h = precision[free, free]
    return np.maximum(z - tau * h, 0) / h**2


def nominal_gradient(gram, length_sq, precision, valid, tau):
    direction = precision[:, 2 - valid]
    z = direction @ gram @ direction
    angular_slope = length_sq / (tau + np.sqrt(tau**2 + 4 * length_sq * z))
    return (precision - tau * np.linalg.inv(gram)) / 2 - angular_slope * np.outer(direction, direction)


def contact_on_first_label(gamma, covariance, tau):
    initial_length, initial_gram = contact(gamma, 1, tau)
    precision = np.linalg.inv(covariance)
    upper = np.triu_indices(2)

    def supports(state):
        x, cross, y, length_sq, multiplier = state
        gram = np.array([[x, cross], [cross, y]])
        competitor_length = profiled_length(gram, precision, 2, tau)
        a = nominal_gradient(gram, length_sq, precision, 1, tau)
        j = nominal_gradient(gram, competitor_length, precision, 2, tau)
        return np.r_[nominal_cost(gram, length_sq, covariance, 1, tau) - 1,
                     nominal_cost(gram, competitor_length, covariance, 2, tau) - 1,
                     (a + multiplier * j)[upper]]

    # Refine the conic solution with the two unit costs and the opposing normals.
    initial = np.r_[initial_gram[upper], initial_length, 1.0]
    solved = root(supports, initial, tol=1e-11)
    x, cross, y, length_sq, multiplier = solved.x
    gram = np.array([[x, cross], [cross, y]])
    if (not solved.success or np.max(np.abs(supports(solved.x))) > 1e-10
            or multiplier <= 0 or np.min(np.linalg.eigvalsh(gram)) <= 0):
        raise ArithmeticError("Contact did not satisfy the supporting equations.")
    if not 3.14935336 < np.sqrt(length_sq) < 3.14935337:
        raise ArithmeticError("Contact falls outside the rational enclosure.")
    return length_sq, gram, nominal_gradient(gram, length_sq, precision, 1, tau)


def make_figure(path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.lines import Line2D
    from matplotlib.patches import Patch

    tau = 1.0
    gamma = np.asarray(EXAMPLE["gamma"])
    covariance = DIFFERENCES.T @ gamma @ DIFFERENCES
    precision = np.linalg.inv(covariance)
    contact_length, star, normal = contact_on_first_label(gamma, covariance, tau)
    lengths = [2.70, np.sqrt(contact_length), 3.50]

    # Every panel uses these same physical diagonal coordinates and cross entry.
    x, y = np.meshgrid(np.linspace(0.9, 5.4, 501), np.linspace(1.65, 6.35, 501))
    grams = np.empty(x.shape + (2, 2))
    grams[..., 0, 0], grams[..., 1, 1] = x, y
    grams[..., 0, 1] = grams[..., 1, 0] = star[0, 1]
    if np.min(x * y - star[0, 1]**2) <= 0:
        raise ArithmeticError("Plotting window includes non-positive definite Grams.")

    best_competitor = profiled_length(grams, precision, 2, tau)
    competitor = nominal_cost(grams, best_competitor, covariance, 2, tau)
    witness = np.array([[2.30, star[0, 1]], [star[0, 1], 2.80]])
    witness_costs = [nominal_cost(witness, lengths[0]**2, covariance, 1, tau),
                     nominal_cost(witness, profiled_length(witness, precision, 2, tau),
                                  covariance, 2, tau)]
    if max(witness_costs) >= 1:
        raise ArithmeticError("The chosen witness must lie inside both sublevels.")

    # For B above contact the fixed nominal supporting plane strictly separates
    # the sets. Its offset is affine in B by the Gaussian cumulant formula.
    chol = np.linalg.cholesky(covariance)
    tilt = chol.T @ normal @ chol
    direction = np.linalg.solve(chol, np.array([0.0, 1.0]))
    slope = direction @ tilt @ np.linalg.solve(np.eye(2) - 2 * tilt, direction)
    gap = -(lengths[2]**2 - contact_length) * slope
    if gap <= 0:
        raise ArithmeticError("Expected strict separation beyond contact.")

    blue, orange = "#195b78", "#a94e25"
    fig, axes = plt.subplots(1, 3, figsize=(7.4, 3.35), sharex=True, sharey=True)
    fig.subplots_adjust(left=.072, right=.985, bottom=.245, top=.83, wspace=.105)
    for axis, length, title in zip(axes, lengths, ["Overlap", "Contact", "Separation"]):
        nominal = nominal_cost(grams, length**2, covariance, 1, tau)
        axis.contourf(x, y, nominal, levels=[-np.inf, 1], colors=[blue], alpha=.22)
        axis.contourf(x, y, competitor, levels=[-np.inf, 1], colors=[orange], alpha=.21)
        axis.contour(x, y, nominal, levels=[1], colors=[blue], linewidths=1.55)
        axis.contour(x, y, competitor, levels=[1], colors=[orange], linestyles="--", linewidths=1.55)
        axis.set(xlim=(x.min(), x.max()), ylim=(y.min(), y.max()), aspect="equal",
                 xticks=[1, 2, 3, 4, 5], yticks=[2, 3, 4, 5, 6])
        axis.tick_params(labelsize=10, length=3)
        axis.spines[["top", "right"]].set_visible(False)
        length_label = rf"$c_*={length:.5f}$" if title == "Contact" else rf"$c={length:.2f}$"
        axis.set_title(title + "\n" + length_label, fontsize=11.6, linespacing=1.12, pad=5)

    center = axes[1]
    endpoints = np.array([x.min(), x.max()])
    support_y = star[1, 1] - normal[0, 0] / normal[1, 1] * (endpoints - star[0, 0])
    center.plot(endpoints, support_y, color="#313131", lw=1.0, linestyle=":")
    center.plot(star[0, 0], star[1, 1], "o", ms=4.2, color="#202020")
    center.annotate(r"$H_*$", xy=(star[0, 0], star[1, 1]), xytext=(3.45, 4.60),
                    fontsize=10, arrowprops=dict(arrowstyle="-", lw=.65, color="#333333"))
    axes[0].set_ylabel(r"$H_{22}$", fontsize=11, labelpad=2)
    axes[1].set_xlabel(r"$H_{11}$", fontsize=11, labelpad=0)
    handles = [
        Patch(facecolor="#ccdee5", edgecolor=blue, label=r"$N_{1,1}(H,c^2)\leq 1$"),
        Patch(facecolor="#eddbd0", edgecolor=orange, linestyle="--", label=r"$J_{1,2}(H)\leq 1$"),
        Line2D([], [], color="#313131", ls=":", label=r"$\mathrm{tr}(AH)=h$"),
    ]
    fig.legend(handles=handles, loc="lower center", ncol=3, frameon=False,
               fontsize=10, handlelength=2.0, columnspacing=2.2, bbox_to_anchor=(.5, .01))
    fig.savefig(path, metadata={"Creator": "label_contact_geometry.py", "CreationDate": None})
    plt.close(fig)
    print(f"Contact c={np.sqrt(contact_length):.10f}, H12={star[0, 1]:.10f}")
    print(f"Strict-overlap witness costs {witness_costs[0]:.6f}, {witness_costs[1]:.6f}")
    print(f"Separation in the supporting functional at c={lengths[2]:.2f}: {gap:.6f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", type=Path, required=True, help="output PDF path")
    make_figure(parser.parse_args().figure)

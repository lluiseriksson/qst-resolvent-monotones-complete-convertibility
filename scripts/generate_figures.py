#!/usr/bin/env python3
"""
Generate publication-grade 300-DPI figures for Paper 109.
"""
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def make_fig1():
    fig, axes = plt.subplots(1, 2, figsize=(11.6, 4.1))

    # Panel (a): De Leon Sec. V.D Counterexample Resolvent Curve c_lam(rho) vs c_lam(sigma)
    ax = axes[0]
    lams = np.linspace(0.0, 1.5, 600)
    c_rho = 0.3 - 0.02 / (0.1 + lams)
    c_sig = 0.4 - 0.18 / (0.6 + lams)

    ax.plot(lams, c_rho, "-", color="#1b4f72", lw=2.2, label=r"Source $c_\lambda(\rho) = \frac{3}{10} - \frac{1/50}{\lambda + 1/10}$")
    ax.plot(lams, c_sig, "--", color="#c0392b", lw=2.2, label=r"Target $c_\lambda(\sigma) = \frac{4}{10} - \frac{9/50}{\lambda + 6/10}$")
    mask = lams <= 0.9
    ax.fill_between(lams[mask], c_sig[mask], c_rho[mask], color="#e74c3c", alpha=0.18,
                    label=r"Obstruction region $c_\lambda(\sigma) < c_\lambda(\rho)$ ($\lambda \in (0, 9/10)$)")
    # Mark rational witness lambda = 3/20 = 0.15
    ax.plot([0.15, 0.15], [0.16, 0.22], "k-", lw=1.4)
    ax.plot([0.15], [0.22], "o", color="#1b4f72", ms=6)
    ax.plot([0.15], [0.16], "o", color="#c0392b", ms=6)
    ax.annotate(r"$\lambda = 3/20$:" "\n" r"$c_\lambda(\sigma)-c_\lambda(\rho) = -\frac{3}{50}$",
                xy=(0.15, 0.195), xytext=(0.24, 0.302),
                arrowprops=dict(arrowstyle="->", color="#2c3e50", lw=1.2),
                fontsize=8.4, bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#bdc3c7"))
    ax.set_xlabel(r"Resolvent parameter $\lambda$")
    ax.set_ylabel(r"Resolvent monotone $c_\lambda(\cdot)$")
    ax.set_title(r"(a) Scalar Resolvent Obstruction on De Leon Eq. (64)")
    ax.set_xlim(0.0, 1.5)
    ax.set_ylim(0.08, 0.36)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="lower right", frameon=True)

    # Panel (b): Exact Closed-Form Analytic Boundary for De Leon Fig. 3 Family sigma_eps(q, r)
    ax = axes[1]
    qs = np.linspace(0.29, 1.0, 420)
    # Physical positivity boundary sqrt(q(1-q))
    r_phys = np.sqrt(np.maximum(qs * (1.0 - qs), 0.0))
    ax.plot(qs, r_phys, ":", color="#7f8c8d", lw=1.4, label=r"Physicality $\sqrt{q(1-q)}$")

    colors = {0.0: "#1b4f72", 0.03: "#117864", 0.15: "#8e44ad"}
    for eps, col in colors.items():
        qe = (1 - eps) * qs + eps / 3.0
        se = (1 - eps) * (1 - qs) + eps / 3.0
        valid = qe >= 0.3 - 1e-12
        q_v = qs[valid]
        qe_v = qe[valid]
        se_v = se[valid]
        dq = np.maximum(qe_v - 0.3, 0.0)
        # Texture-weight upper bound
        r_tw = np.minimum(np.sqrt(np.maximum(q_v * (1 - q_v), 0.0)),
                          np.sqrt(np.maximum(se_v * (qe_v - 0.1), 0.0)) / (1 - eps))
        # Exact two-regime analytic resolvent boundary (Theorem 2)
        in_tw = se_v <= 0.1 + dq / 2.0
        re_exact = np.where(in_tw,
                            np.sqrt(np.maximum(se_v * (qe_v - 0.1), 0.0)),
                            math.sqrt(0.02) + np.sqrt(np.maximum(dq * (se_v - 0.1), 0.0)))
        r_exact = np.minimum(np.sqrt(np.maximum(q_v * (1 - q_v), 0.0)), re_exact / (1 - eps))

        if eps == 0.0:
            ax.plot(q_v, r_tw, "--", color="#c0392b", lw=1.5, label=r"Texture-weight bound ($\varepsilon=0$)")
            ax.fill_between(q_v, r_exact, r_tw, where=(r_tw > r_exact), color="#e74c3c", alpha=0.14,
                            label=r"Unreachable gap ($\varepsilon=0$)")
            ax.plot(q_v, r_exact, "-", color=col, lw=2.3, label=r"Exact Thm. 2 ($\varepsilon=0$, $q^*=0.70$)")
            ax.plot([0.70], [math.sqrt(0.3 * 0.6)], "o", color=col, ms=5.5)
            ax.plot([0.40], [math.sqrt(0.18)], "x", color="#c0392b", ms=7.5, mew=2.0, label=r"De Leon $\sigma$ ($q=0.4, r=\sqrt{0.18}$)")
        else:
            ax.plot(q_v, r_exact, "-", color=col, lw=1.8, label=rf"Exact Thm. 2 ($\varepsilon={eps:.2f}$)")

    ax.set_xlabel(r"Population parameter $q$")
    ax.set_ylabel(r"Maximum reachable coherence $r_{\max}(\varepsilon, q)$")
    ax.set_title(r"(b) Exact Closed-Form Qutrit Reachability (Zero SDPs)")
    ax.set_xlim(0.28, 1.0)
    ax.set_ylim(0.0, 0.54)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="lower center", frameon=True, fontsize=7.5, ncol=2)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig1_resolvent_and_qutrit_boundary.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, axes = plt.subplots(1, 2, figsize=(11.4, 4.0))

    # Panel (a): Quantum Resolvent vs Classical Eigenbasis Blackwell Majorization on Exact Rational Qutrit
    ax = axes[0]
    mu_r = np.array([1 / 25, 7 / 25, 17 / 25])
    w_r = np.array([1 / 5, 4 / 5, 0.0])
    mu_s = np.array([1 / 10, 11 / 25, 23 / 50])
    w_s = np.array([9 / 25, 16 / 25, 0.0])

    ts = np.linspace(0.0, 0.55, 400)
    b_r = np.sum(w_r[:, None] * np.maximum(0.0, ts[None, :] - mu_r[:, None]), axis=0)
    b_s = np.sum(w_s[:, None] * np.maximum(0.0, ts[None, :] - mu_s[:, None]), axis=0)

    ax.plot(ts, b_r, "-", color="#1b4f72", lw=2.2, label=r"Source Blackwell $B_\rho(t) = \sum w_j (t-\mu_j)_+$")
    ax.plot(ts, b_s, "--", color="#c0392b", lw=2.2, label=r"Target Blackwell $B_\sigma(t) = \sum v_k (t-\nu_k)_+$")
    ax.fill_between(ts, b_r, b_s, where=(b_s > b_r), color="#e74c3c", alpha=0.20,
                    label=r"Classical Blackwell violated ($B_\sigma > B_\rho$)")
    ax.axvline(7 / 25, color="#7f8c8d", ls=":", lw=1.2)
    ax.annotate(r"$t = 7/25$:" "\n" r"$B_\sigma - B_\rho = +\frac{21}{1250}$" "\n" r"yet $\rho \longrightarrow \sigma$ strictly!",
                xy=(7 / 25, 81 / 1250), xytext=(0.04, 0.145),
                arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.2),
                fontsize=8.3, bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#bdc3c7"))
    ax.set_xlabel(r"Threshold $t$")
    ax.set_ylabel(r"Blackwell convex test $B(t)$")
    ax.set_title(r"(a) Strict Quantum Advantage Beyond Blackwell (Thm. 3a)")
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", frameon=True, fontsize=7.8)

    # Panel (b): Resolvent Dominance g_rho(lam) - g_sig(lam) > 0 AND Kraus-Rank Reduction
    ax = axes[1]
    Ds = np.arange(2, 11)
    k_deleon = 1 + Ds * (Ds - 1)
    k_gsp = 1 + (Ds - 1) ** 2
    k_boundary = Ds

    ax.plot(Ds, k_deleon, "-s", color="#c0392b", lw=2.0, ms=5.5, label=r"De Leon Cor. 3 general: $1 + D(D-1)$")
    ax.plot(Ds, k_gsp, "--^", color="#d35400", lw=1.6, ms=5.0, label=r"De Leon Cor. 3 GSP: $1 + (D-1)^2$")
    ax.plot(Ds, k_boundary, "-o", color="#117864", lw=2.2, ms=5.5, label=r"Sharp rank-1 remainder boundary: $D$ (Thm. 3b)")
    ax.fill_between(Ds, k_boundary, k_deleon, color="#117864", alpha=0.12, label=r"Saved $(D-1)^2$ Kraus operators")
    ax.set_xlabel(r"Hilbert-space dimension $D$")
    ax.set_ylabel(r"Kraus-rank upper bound")
    ax.set_title(r"(b) Sharp Boundary Kraus-Rank Reduction (Thm. 3b)")
    ax.set_xticks(Ds)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", frameon=True, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig2_quantum_advantage_and_kraus.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("FIGURES_GENERATED=OK")

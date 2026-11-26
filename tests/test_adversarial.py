#!/usr/bin/env python3
"""
56 Adversarial pytest tests for Paper 109:
  "Complete Scalar Resolvent Characterization, Closed-Form Qutrit Boundaries,
   and Quantum-Coherence Advantage Beyond Blackwell Majorization in Quantum-State Texture"
"""
import ast
from fractions import Fraction
import hashlib
import json
import math
import re
from pathlib import Path
import numpy as np
import cvxpy as cp
import pytest

ROOT = Path(__file__).resolve().parent.parent
VERIFY_PATH = ROOT / "verification" / "verify_all.py"
CERT_DIR = ROOT / "certificates"
LEAN_PATH = ROOT / "lean" / "QstResolventComplete.lean"

import sys
sys.path.insert(0, str(ROOT / "verification"))
import verify_all as va


def qst_sdp_feasible(rho: np.ndarray, sigma: np.ndarray):
    D = rho.shape[0]
    evals, evecs = np.linalg.eigh(rho)
    L = evecs @ np.diag(np.sqrt(np.maximum(evals, 0.0)))
    T = cp.Variable((D - 1, D - 1), complex=True)
    t = cp.Variable()
    M_TL = cp.vstack([L[0:1, :], T @ L[1:, :]])
    prob = cp.Problem(cp.Maximize(t), [
        cp.bmat([[np.eye(D - 1), T], [T.H, np.eye(D - 1)]]) >> 0,
        cp.bmat([[sigma, M_TL], [M_TL.H, np.eye(D)]]) >> t * np.eye(2 * D),
    ])
    prob.solve(solver=cp.CLARABEL)
    return float(prob.value), T.value


def c_lam_matrix(rho: np.ndarray, lam: float) -> float:
    D = rho.shape[0]
    p = rho[0, 0].real
    x = rho[1:, 0]
    R = rho[1:, 1:]
    return float(p - (x.conj() @ np.linalg.solve(R + lam * np.eye(D - 1), x)).real)


# ---------------------------------------------------------------------------
# Group 1: AST Zero-Float Audit, Certificates & Lean Integrity (Tests 1-8)
# ---------------------------------------------------------------------------
def test_01_ast_zero_float_literals():
    tree = ast.parse(VERIFY_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal in verify_all.py: {node.value}")


def test_02_ast_no_float_calls_or_imports():
    tree = ast.parse(VERIFY_PATH.read_text(encoding="utf-8"))
    banned = {"math", "cmath", "numpy", "scipy", "cvxpy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                assert a.name.split(".")[0] not in banned
        if isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in banned
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float"


def test_03_manifest_has_16_certs():
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert m["certificate_count"] == 16 and len(m["certificates"]) == 16


def test_04_all_16_cert_sha256_match():
    m = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    for e in m["certificates"]:
        raw = (CERT_DIR / e["file"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == e["sha256"]
        assert len(raw) == e["bytes"]


def test_05_lean_18_theorems_zero_sorry():
    src = LEAN_PATH.read_text(encoding="utf-8")
    no_blk = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = "\n".join(line.split("--")[0] for line in no_blk.splitlines())
    assert "sorry" not in code and "axiom " not in code
    assert sum(1 for line in src.splitlines() if line.startswith("theorem ")) == 18


def test_06_lean_prints_18_axioms():
    src = LEAN_PATH.read_text(encoding="utf-8")
    assert sum(1 for line in src.splitlines() if line.startswith("#print axioms ")) == 18


def test_07_figures_exist():
    for fn in ["fig1_resolvent_and_qutrit_boundary.png", "fig2_quantum_advantage_and_kraus.png"]:
        p = ROOT / "paper" / "figures" / fn
        assert p.exists() and p.stat().st_size > 20000


def test_08_cert16_master_fields():
    c16 = json.loads((CERT_DIR / "cert16_master_summary_certificate.json").read_text(encoding="utf-8"))
    assert c16["target_arxiv"] == "2611.34865v1"
    assert c16["zero_float_policy"] is True and c16["certificates_count"] == 16


# ---------------------------------------------------------------------------
# Group 2: Theorem 1 — Complete Resolvent Equivalence Across D = 2, 3, 4, 5 (Tests 9-24)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("D,seed", [(2, 1), (3, 2), (3, 3), (4, 4), (4, 5), (5, 6)])
def test_09_to_14_sherman_morrison_and_helstrom_equivalence(D, seed):
    rng = np.random.default_rng(seed)
    A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    rho = A @ A.conj().T
    rho /= np.trace(rho)
    f1 = np.zeros((D, D))
    f1[0, 0] = 1.0
    for lam in [0.01, 0.1, 0.5, 2.0, 10.0]:
        c_val = c_lam_matrix(rho, lam)
        g_val = np.linalg.inv(rho + lam * np.eye(D))[0, 0].real
        assert abs(g_val - 1.0 / (lam + c_val)) < 1e-12
        # Helstrom equivalence: rho - t(lam) f1 has minimum eigenvalue EXACTLY -lam!
        t_lam = lam + c_val
        eigs = np.linalg.eigvalsh(rho - t_lam * f1)
        assert abs(eigs[0] - (-lam)) < 1e-11
        assert eigs[1] >= -1e-12  # At most ONE negative eigenvalue!
        tr_norm = np.sum(np.abs(eigs))
        assert abs(tr_norm - (1.0 - t_lam + 2.0 * lam)) < 1e-11


@pytest.mark.parametrize("D,seed", [(3, 101), (3, 102), (4, 103), (4, 104), (5, 105)])
def test_15_to_19_random_convertibility_iff_resolvent(D, seed):
    """Test 15 random pairs per (D, seed) = 75 random mixed-state pairs across D=3,4,5."""
    rng = np.random.default_rng(seed)
    lams = np.concatenate([[1e-6, 1e-4, 1e-3], np.geomspace(1e-3, 1e3, 150), [1e5]])
    for _ in range(15):
        A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        rho = A @ A.conj().T; rho /= np.trace(rho)
        B = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        sigma = B @ B.conj().T; sigma /= np.trace(sigma)
        min_gap = min(c_lam_matrix(sigma, l) - c_lam_matrix(rho, l) for l in lams)
        if abs(min_gap) < 1e-4:
            continue  # Skip razor-edge numerical ambiguity
        slack, _ = qst_sdp_feasible(rho, sigma)
        assert (min_gap > 0) == (slack > -1e-6)


@pytest.mark.parametrize("D,seed", [(3, 201), (4, 202), (5, 203)])
def test_20_to_22_support_function_equality_R_eq_C(D, seed):
    """Directly verify min_{sigma in R(rho)} Tr(H sigma) == min_{c_lam >= c_lam(rho)} Tr(H sigma)."""
    rng = np.random.default_rng(seed)
    A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    rho = A @ A.conj().T; rho /= np.trace(rho)
    M = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    H = 0.5 * (M + M.conj().T)
    evals, evecs = np.linalg.eigh(rho)
    L = evecs @ np.diag(np.sqrt(np.maximum(evals, 0.0)))
    T = cp.Variable((D - 1, D - 1), complex=True)
    sig_R = cp.Variable((D, D), hermitian=True)
    M_TL = cp.vstack([L[0:1, :], T @ L[1:, :]])
    p_R = cp.Problem(cp.Minimize(cp.real(cp.trace(H @ sig_R))), [
        sig_R >> 0, cp.trace(sig_R) == 1,
        cp.bmat([[np.eye(D - 1), T], [T.H, np.eye(D - 1)]]) >> 0,
        cp.bmat([[sig_R, M_TL], [M_TL.H, np.eye(D)]]) >> 0,
    ])
    p_R.solve(solver=cp.CLARABEL)

    sig_C = cp.Variable((D, D), hermitian=True)
    lams = np.concatenate([[0.0, 1e-5, 1e-4], np.geomspace(1e-3, 1e2, 90), [1e3, 1e5]])
    cons = [sig_C >> 0, cp.trace(sig_C) == 1]
    for l in lams:
        cr = c_lam_matrix(rho, l + 1e-12)
        cons.append(sig_C + np.diag([-cr] + [l] * (D - 1)) >> 0)
    p_C = cp.Problem(cp.Minimize(cp.real(cp.trace(H @ sig_C))), cons)
    p_C.solve(solver=cp.CLARABEL)
    assert abs(p_R.value - p_C.value) < 5e-4


def test_23_sylvester_simultaneous_diagonalization_dual_identity():
    """Verify the Theorem 1 proof identity directly on a random non-commuting (H1, M, rho) in D=4."""
    rng = np.random.default_rng(77)
    D = 4
    A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    rho = A @ A.conj().T; rho /= np.trace(rho)
    p, x, R = rho[0, 0].real, rho[1:, 0], rho[1:, 1:]
    B = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    H = B @ B.conj().T + 0.1 * np.eye(D)
    h0, w, H1 = H[0, 0].real, H[1:, 0], H[1:, 1:]
    C = rng.normal(size=(D - 1, D - 1)) + 1j * rng.normal(size=(D - 1, D - 1))
    M = C @ C.conj().T + 0.05 * np.eye(D - 1)
    # Simultaneous congruence: P^H H1 P = I, P^H M P = diag(lams)
    e1, u1 = np.linalg.eigh(H1)
    H1_mhalf = u1 @ np.diag(1.0 / np.sqrt(e1)) @ u1.conj().T
    M_tilde = H1_mhalf @ M @ H1_mhalf
    lams, V = np.linalg.eigh(M_tilde)
    P = H1_mhalf @ V
    Q = np.linalg.inv(P)
    assert np.linalg.norm(P.conj().T @ H1 @ P - np.eye(D - 1)) < 1e-12
    assert np.linalg.norm(P.conj().T @ M @ P - np.diag(lams)) < 1e-12
    w_tilde = P.conj().T @ w
    # Solve Sylvester H1 T R + M T = -w x^H via row-wise closed form:
    T_tilde = np.zeros((D - 1, D - 1), dtype=complex)
    for j in range(D - 1):
        T_tilde[j, :] = -w_tilde[j] * (x.conj() @ np.linalg.inv(R + lams[j] * np.eye(D - 1)))
    T_opt = P @ T_tilde
    assert np.linalg.norm(H1 @ T_opt @ R + M @ T_opt + np.outer(w, x.conj())) < 1e-11
    # Check exact Lagrangian value == resolvent sum!
    L_val = (h0 * p + 2 * np.real(w.conj() @ T_opt @ x)
             + np.real(np.trace(T_opt.conj().T @ H1 @ T_opt @ R))
             + np.real(np.trace(M @ (T_opt @ T_opt.conj().T - np.eye(D - 1)))))
    Delta0 = h0 - np.real(w.conj() @ np.linalg.solve(H1, w))
    assert Delta0 >= -1e-12
    res_val = Delta0 * p + sum(
        (abs(w_tilde[j]) ** 2) * c_lam_matrix(rho, float(lams[j])) - float(lams[j]) * float(np.sum(np.abs(Q[j, :]) ** 2))
        for j in range(D - 1)
    )
    assert abs(L_val - res_val) < 1e-11


def test_24_equal_grand_sum_conversion_characterized_by_resolvent():
    """Verify Theorem 1 holds even on the singular boundary q == p (De Leon Corollary 6)."""
    rho = np.array([[0.3, 0.1, 0.0], [0.1, 0.2, 0.0], [0.0, 0.0, 0.5]])
    # Under T = diag(0.5, 0), sigma has same p = 0.3, y = 0.05, s1 >= 0.05
    T = np.diag([0.5, 0.0])
    A = np.diag([1.0, 0.5, 0.0])
    sig_ok = A @ rho @ A + np.diag([0.0, 0.1, 0.55])
    assert abs(np.trace(sig_ok) - 1.0) < 1e-12
    for l in [1e-4, 0.05, 0.5, 5.0]:
        assert c_lam_matrix(sig_ok, l) >= c_lam_matrix(rho, l) - 1e-12
    slack, _ = qst_sdp_feasible(rho, sig_ok)
    assert slack >= -1e-6


# ---------------------------------------------------------------------------
# Group 3: Theorem 2 — Closed-Form Qutrit Boundary & De Leon Fig. 3 (Tests 25-38)
# ---------------------------------------------------------------------------
def test_25_deleon_counterexample_infeasible_and_witnessed_at_3_20():
    rho = np.array([[0.3, math.sqrt(0.02), 0.0], [math.sqrt(0.02), 0.1, 0.0], [0.0, 0.0, 0.6]])
    sig = np.array([[0.4, math.sqrt(0.18), 0.0], [math.sqrt(0.18), 0.6, 0.0], [0.0, 0.0, 0.0]])
    slack, _ = qst_sdp_feasible(rho, sig)
    assert slack < -1e-3
    assert abs((c_lam_matrix(sig, 0.15) - c_lam_matrix(rho, 0.15)) - (-0.06)) < 1e-12


@pytest.mark.parametrize("eps,q", [
    (0.0, 0.35), (0.0, 0.40), (0.0, 0.55), (0.0, 0.70), (0.0, 0.85),
    (0.03, 0.40), (0.03, 0.60), (0.03, 0.85), (0.15, 0.40), (0.15, 0.75),
])
def test_26_to_35_deleon_fig3_exact_formula_matches_sdp(eps, q):
    rho = np.array([[0.3, math.sqrt(0.02), 0.0], [math.sqrt(0.02), 0.1, 0.0], [0.0, 0.0, 0.6]])
    evals, evecs = np.linalg.eigh(rho)
    L = evecs @ np.diag(np.sqrt(np.maximum(evals, 0.0)))
    qe = (1 - eps) * q + eps / 3.0
    se = (1 - eps) * (1 - q) + eps / 3.0
    dq = qe - 0.3
    re_max = math.sqrt(se * (qe - 0.1)) if se <= 0.1 + dq / 2.0 else math.sqrt(0.02) + math.sqrt(dq * (se - 0.1))
    r_analytic = min(math.sqrt(q * (1 - q)), re_max / (1 - eps))

    r_var = cp.Variable(nonneg=True)
    T = cp.Variable((2, 2), complex=True)
    re_v = (1 - eps) * r_var
    sig = cp.bmat([[qe, re_v, 0.0], [re_v, se, 0.0], [0.0, 0.0, eps / 3.0]])
    M_TL = cp.vstack([L[0:1, :], T @ L[1:, :]])
    prob = cp.Problem(cp.Maximize(r_var), [
        r_var <= math.sqrt(q * (1 - q)),
        cp.bmat([[np.eye(2), T], [T.H, np.eye(2)]]) >> 0,
        cp.bmat([[sig, M_TL], [M_TL.H, np.eye(3)]]) >> 0,
    ])
    prob.solve(solver=cp.CLARABEL)
    assert abs(prob.value - r_analytic) < 1e-7


def test_36_deleon_fig3_exact_rmax_at_q_04_eps_0():
    r_exact = (math.sqrt(2) + math.sqrt(5)) / 10.0
    assert abs(r_exact - 0.3650281539872885) < 1e-12
    assert r_exact < math.sqrt(0.18)


def test_37_rank1_coherence_c1_derivative_and_nondegenerate_tw_contraction():
    """Verify exact C^1 continuity AND non-degenerate (r0 != x0) texture-weight contraction t*."""
    p0, r0, x0, q_v = 0.3, 0.1, math.sqrt(0.02), 0.4
    dq = q_v - p0
    s_trans = r0 + (r0 ** 2 * dq) / (x0 ** 2)
    h = 1e-7
    y_left = math.sqrt((s_trans - h) * (dq + x0 ** 2 / r0))
    y_mid = math.sqrt(s_trans * (dq + x0 ** 2 / r0))
    y_right = x0 + math.sqrt(dq * (s_trans + h - r0))
    assert abs(y_mid - (x0 + math.sqrt(dq * (s_trans - r0)))) < 1e-14
    d_left = (y_mid - y_left) / h
    d_right = (y_right - y_mid) / h
    assert abs(d_left - d_right) < 1e-5
    # Non-degenerate r0 != x0 texture-weight contraction check (p=3/10, r0=1/10, x0=1/20, dq=1/5, s0=1/5):
    p_nd, r_nd, x_nd, dq_nd, s_nd = 0.3, 0.1, 0.05, 0.2, 0.2
    s_star_nd = r_nd + (r_nd ** 2 * dq_nd) / (x_nd ** 2)
    assert abs(s_star_nd - 0.9) < 1e-14 and s_nd < s_star_nd
    y_max_nd = math.sqrt(s_nd * (dq_nd + x_nd ** 2 / r_nd))
    t_star = x_nd * y_max_nd / (r_nd * dq_nd + x_nd ** 2)
    assert 0.0 < t_star < 1.0
    assert abs(t_star ** 2 - s_nd / s_star_nd) < 1e-14
    # Full 2x2 remainder matrix PSD check at t_star:
    rem_2x2 = np.array([[dq_nd, y_max_nd - t_star * x_nd], [y_max_nd - t_star * x_nd, s_nd - t_star ** 2 * r_nd]])
    eigs_rem = np.linalg.eigvalsh(rem_2x2)
    assert eigs_rem[0] >= -1e-14 and eigs_rem[1] > 0.1


def test_38_qubit_D2_reduces_to_two_scalar_monotones():
    """Verify Theorem 1 collapses identically to (T_g, T_w) in D = 2 (no interior obstruction)."""
    rng = np.random.default_rng(38)
    for _ in range(30):
        A = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        rho = A @ A.conj().T; rho /= np.trace(rho)
        B = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        sig = B @ B.conj().T; sig /= np.trace(sig)
        p, r = rho[0, 0].real, rho[1, 1].real
        q, s = sig[0, 0].real, sig[1, 1].real
        c0_r = p - abs(rho[0, 1]) ** 2 / r
        c0_s = q - abs(sig[0, 1]) ** 2 / s
        # In D=2, r = 1 - p and s = 1 - q, so q >= p implies s <= r ALWAYS!
        # Therefore s <= r + r^2(q-p)/x^2 ALWAYS holds -> texture-weight regime ALWAYS applies!
        if q >= p + 1e-4 and c0_s >= c0_r + 1e-4:
            for l in [1e-4, 0.05, 0.5, 5.0]:
                assert c_lam_matrix(sig, l) >= c_lam_matrix(rho, l) - 1e-12


# ---------------------------------------------------------------------------
# Group 4: Theorem 3 — Quantum Advantage Beyond Blackwell, Kraus Rank & Dilution (Tests 39-56)
# ---------------------------------------------------------------------------
def test_39_qutrit_separation_exact_eigenvalues_and_weights():
    rho = np.array([[29 / 125, 12 / 125, 0], [12 / 125, 11 / 125, 0], [0, 0, 17 / 25]])
    sig = np.array([[397 / 1250, 102 / 625, 0], [102 / 625, 139 / 625, 0], [0, 0, 23 / 50]])
    er, vr = np.linalg.eigh(rho)
    es, vs = np.linalg.eigh(sig)
    assert np.allclose(sorted(er), [1 / 25, 7 / 25, 17 / 25], atol=1e-14)
    assert np.allclose(sorted(es), [1 / 10, 11 / 25, 23 / 50], atol=1e-14)
    wr = np.abs(vr[0, :]) ** 2
    ws = np.abs(vs[0, :]) ** 2
    assert np.allclose(wr, [1 / 5, 4 / 5, 0.0], atol=1e-14)
    assert np.allclose(ws, [9 / 25, 16 / 25, 0.0], atol=1e-14)


def test_40_qutrit_separation_explicit_CPTP_channel_verified():
    """Explicitly construct the 4-Kraus CPTP map Lambda(f1)=f1, Lambda(rho)=sigma and verify."""
    rho = np.array([[29 / 125, 12 / 125, 0], [12 / 125, 11 / 125, 0], [0, 0, 17 / 25]])
    sig = np.array([[397 / 1250, 102 / 625, 0], [102 / 625, 139 / 625, 0], [0, 0, 23 / 50]])
    K0 = np.diag([1.0, 1.0, 0.0])
    Delta = sig - K0 @ rho @ K0.T
    evals, evecs = np.linalg.eigh(Delta)
    assert np.all(evals > 1e-3)
    omega = Delta / np.trace(Delta)
    ow, ov = np.linalg.eigh(omega)
    # 3 residual Kraus operators K_a = sqrt(ow[a]) * |ov_a><e_2| (since I - T^H T = |e_2><e_2| has rank 1!)
    e2 = np.array([0.0, 0.0, 1.0])
    kraus = [K0] + [math.sqrt(ow[a]) * np.outer(ov[:, a], e2) for a in range(3)]
    assert len(kraus) == 4  # Strictly beats De Leon Corollary 3 ceiling 7!
    # Check CPTP: sum K_i^H K_i == I_3
    tp = sum(K.conj().T @ K for K in kraus)
    assert np.allclose(tp, np.eye(3), atol=1e-14)
    # Check QST free: Lambda(f1) == f1
    f1 = np.diag([1.0, 0.0, 0.0])
    assert np.allclose(sum(K @ f1 @ K.conj().T for K in kraus), f1, atol=1e-14)
    # Check conversion: Lambda(rho) == sigma
    assert np.allclose(sum(K @ rho @ K.conj().T for K in kraus), sig, atol=1e-14)


def test_41_qutrit_separation_classical_blackwell_strictly_fails():
    mu_r, w_r = np.array([1 / 25, 7 / 25, 17 / 25]), np.array([1 / 5, 4 / 5, 0.0])
    mu_s, w_s = np.array([1 / 10, 11 / 25, 23 / 50]), np.array([9 / 25, 16 / 25, 0.0])
    t = 7 / 25
    b_r = float(np.sum(w_r * np.maximum(0.0, t - mu_r)))
    b_s = float(np.sum(w_s * np.maximum(0.0, t - mu_s)))
    assert abs((b_s - b_r) - 21 / 1250) < 1e-15


def test_42_classical_blackwell_implies_resolvent_dominance():
    """Verify sufficiency of classical Blackwell dominance via stochastic matrix P."""
    rng = np.random.default_rng(42)
    for _ in range(25):
        D = 4
        mu_r = rng.dirichlet(np.ones(D))
        w_r = rng.dirichlet(np.ones(D))
        # Build a classical Markov kernel P preserving sum_k P_{kj} = 1, and define (mu_s, w_s) via Blackwell garbling:
        # w_s[k] = sum_j P_{kj} w_r[j], mu_s[k] = (sum_j P_{kj} w_r[j] mu_r[j]) / w_s[k] (Jensen => convex order!)
        P = rng.dirichlet(np.ones(D), size=D).T  # columns sum to 1
        w_s = P @ w_r
        mu_s = (P @ (w_r * mu_r)) / w_s
        for lam in [1e-3, 0.05, 0.5, 5.0]:
            gr = float(np.sum(w_r / (mu_r + lam)))
            gs = float(np.sum(w_s / (mu_s + lam)))
            assert gs <= gr + 1e-13


def test_43_free_state_mixing_scaling_numerical_check():
    rng = np.random.default_rng(43)
    D = 4
    A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    sig = A @ A.conj().T; sig /= np.trace(sig)
    f1 = np.zeros((D, D)); f1[0, 0] = 1.0
    for al in [0.1, 0.35, 0.7]:
        sig_a = (1 - al) * sig + al * f1
        for lam in [0.02, 0.3, 2.5]:
            lhs = c_lam_matrix(sig_a, lam)
            rhs = al + (1 - al) * c_lam_matrix(sig, lam / (1 - al))
            assert abs(lhs - rhs) < 1e-13


def test_44_free_state_dilution_threshold_on_deleon_counterexample():
    rho = np.array([[0.3, math.sqrt(0.02), 0.0], [math.sqrt(0.02), 0.1, 0.0], [0.0, 0.0, 0.6]])
    sig = np.array([[0.4, math.sqrt(0.18), 0.0], [math.sqrt(0.18), 0.6, 0.0], [0.0, 0.0, 0.0]])
    f1 = np.diag([1.0, 0.0, 0.0])
    al_exact = (8.0 - math.sqrt(46.0)) / 18.0
    # Strictly below al_exact: infeasible (slack < -1e-3); strictly above al_exact: feasible (rank-2 sig => max slack = 0)!
    s_lo, _ = qst_sdp_feasible(rho, (1 - (al_exact - 0.005)) * sig + (al_exact - 0.005) * f1)
    s_hi, T_hi = qst_sdp_feasible(rho, (1 - (al_exact + 0.005)) * sig + (al_exact + 0.005) * f1)
    assert s_lo < -1e-3 and s_hi > -1e-7
    assert np.linalg.norm(T_hi, 2) <= 1.0 + 1e-6


@pytest.mark.parametrize("q", [0.1, 0.3, 0.5, 0.7, 0.9])
def test_45_to_49_pure_target_resolvent_exact_match(q):
    phi = np.array([math.sqrt(q), math.sqrt(1 - q), 0.0])
    sig = np.outer(phi, phi)
    for lam in [0.05, 0.4, 3.0]:
        assert abs(c_lam_matrix(sig, lam) - (q * lam) / (lam + 1 - q)) < 1e-13


def test_50_pure_source_reduces_to_grand_sum_only():
    """Verify De Leon Corollary 8 (pure source rho -> sigma <=> q >= p) from our Theorem 1!"""
    p = 0.35
    psi = np.array([math.sqrt(p), math.sqrt(1 - p), 0.0])
    rho = np.outer(psi, psi)
    # Wait: c_lam(|psi><psi|) = p*lam/(lam + 1 - p) <= p!
    # Does q >= p ALWAYS imply c_lam(sigma) >= p*lam/(lam + 1 - p)?
    # Check! For ANY state sigma with q >= p: s = Tr(S) = 1 - q <= 1 - p, and y^H S^{-1} y <= q (since sigma >= 0)!
    # Wait: S <= (1 - q) I => (S + lam I)^{-1} >= (1 - q + lam)^{-1} I? Careful: upper bound y^H(S+lam I)^{-1}y!
    # By Cauchy-Schwarz on S^{-1/2} y (norm <= sqrt(q)):
    # y^H (S + lam I)^{-1} y = (S^{-1/2} y)^H S^{1/2}(S + lam I)^{-1} S^{1/2} (S^{-1/2} y)
    # <= q * max_k (s_k / (s_k + lam)) <= q * (1 - q) / (1 - q + lam)!
    # Hence c_lam(sigma) >= q - q(1-q)/(1-q+lam) = q*lam/(lam + 1 - q) >= p*lam/(lam + 1 - p) = c_lam(|psi><psi|)!
    rng = np.random.default_rng(50)
    for _ in range(30):
        B = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        sig = B @ B.conj().T; sig /= np.trace(sig)
        if sig[0, 0].real >= p:
            for lam in [1e-4, 0.1, 1.0, 10.0]:
                assert c_lam_matrix(sig, lam) >= c_lam_matrix(rho, lam) - 1e-13


def test_51_maximally_textured_source_universal():
    """Verify De Leon Corollary 7 (p = 0 => c_lam(rho) = 0 <= c_lam(sigma) for ALL sigma!)."""
    rho = np.diag([0.0, 0.4, 0.6])
    rng = np.random.default_rng(51)
    for _ in range(20):
        B = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        sig = B @ B.conj().T; sig /= np.trace(sig)
        for lam in [1e-4, 0.2, 5.0]:
            assert c_lam_matrix(rho, lam) == 0.0
            assert c_lam_matrix(sig, lam) >= -1e-14


def test_52_unitary_block_invariance_of_resolvent():
    """Verify c_lam((1 oplus U) rho (1 oplus U)^H) == c_lam(rho) identically."""
    rng = np.random.default_rng(52)
    D = 4
    A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    rho = A @ A.conj().T; rho /= np.trace(rho)
    Q_mat, _ = np.linalg.qr(rng.normal(size=(D - 1, D - 1)) + 1j * rng.normal(size=(D - 1, D - 1)))
    U_blk = np.eye(D, dtype=complex)
    U_blk[1:, 1:] = Q_mat
    rho_u = U_blk @ rho @ U_blk.conj().T
    for lam in [0.01, 0.3, 4.0]:
        assert abs(c_lam_matrix(rho, lam) - c_lam_matrix(rho_u, lam)) < 1e-13


def test_53_resolvent_monotonicity_under_random_qst_channels():
    """Verify necessity: for 20 random QST free channels Lambda(f1)=f1, c_lam(Lambda(rho)) >= c_lam(rho)."""
    rng = np.random.default_rng(53)
    D = 4
    for _ in range(20):
        A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        rho = A @ A.conj().T; rho /= np.trace(rho)
        M = rng.normal(size=(D - 1, D - 1)) + 1j * rng.normal(size=(D - 1, D - 1))
        T = M / (np.linalg.norm(M, 2) + 0.1)
        U_op = np.zeros((D, D), dtype=complex); U_op[0, 0] = 1.0; U_op[1:, 1:] = T
        B = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        omega = B @ B.conj().T; omega /= np.trace(omega)
        # Residual channel Phi(Z) = Tr((I - T^H T) Z) * omega
        prob_res = np.real(np.trace((np.eye(D - 1) - T.conj().T @ T) @ rho[1:, 1:]))
        sig = U_op @ rho @ U_op.conj().T + prob_res * omega
        assert abs(np.trace(sig) - 1.0) < 1e-12
        for lam in [1e-3, 0.1, 1.0, 10.0]:
            assert c_lam_matrix(sig, lam) >= c_lam_matrix(rho, lam) - 1e-12


def test_54_resolvent_concavity_and_monotonicity_random_D5():
    rng = np.random.default_rng(54)
    D = 5
    A = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    rho = A @ A.conj().T; rho /= np.trace(rho)
    lams = np.linspace(0.05, 5.0, 50)
    vals = [c_lam_matrix(rho, float(l)) for l in lams]
    for i in range(len(vals) - 1):
        assert vals[i + 1] > vals[i] - 1e-14
    for i in range(len(vals) - 2):
        assert 2 * vals[i + 1] >= vals[i] + vals[i + 2] - 1e-13


def test_55_singular_R_perturbation_stability():
    """Verify Theorem 1 when R and/or S is rank-deficient (singular)."""
    rho = np.array([[0.3, 0.1, 0.0], [0.1, 0.1, 0.0], [0.0, 0.0, 0.6]])
    sig = np.array([[0.4, 0.2, 0.0], [0.2, 0.6, 0.0], [0.0, 0.0, 0.0]])  # S has 0 eigenvalue!
    # Check resolvent: r0=0.1, x0=0.1, dq=0.1, s0=0.6 => s0 > 0.1 + 0.1 = 0.2 (interior!)
    # y_max = 0.1 + sqrt(0.1 * 0.5) = 0.3236 > 0.2 -> CONVERTIBLE!
    for lam in [1e-5, 0.05, 0.5, 5.0]:
        assert c_lam_matrix(sig, lam) > c_lam_matrix(rho, lam)
    slack, T_opt = qst_sdp_feasible(rho, sig)
    assert slack > -1e-7  # Rank-2 sigma has 0 eigenvalue so max PSD slack is 0
    assert np.linalg.norm(T_opt, 2) <= 1.0 + 1e-6


def test_56_d4_cert09_sdp_feasible_cross_check():
    rho = np.array([
        [0.25, 0.1, math.sqrt(1 / 200), 0.05],
        [0.1, 0.1, 0.0, 0.0],
        [math.sqrt(1 / 200), 0.0, 0.25, 0.0],
        [0.05, 0.0, 0.0, 0.4],
    ])
    sig = np.array([
        [0.3, math.sqrt(1 / 200), 0.05, math.sqrt(1 / 800)],
        [math.sqrt(1 / 200), 0.15, 0.0, 0.0],
        [0.05, 0.0, 0.25, 0.0],
        [math.sqrt(1 / 800), 0.0, 0.0, 0.3],
    ])
    assert np.min(np.linalg.eigvalsh(rho)) > 0 and np.min(np.linalg.eigvalsh(sig)) > 0
    slack, _ = qst_sdp_feasible(rho, sig)
    assert slack > 1e-4

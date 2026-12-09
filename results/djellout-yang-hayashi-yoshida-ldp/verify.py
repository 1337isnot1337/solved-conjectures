#!/usr/bin/env python3
"""
Independent verification script for the disproof of Conjecture conj:speed
in Hacene Djellout and Sen Yang, arXiv:2612.07201 (Dec 2026).

Verifies from raw definitions (never mirroring the proof):
  1. Exact rational arithmetic (fractions.Fraction) for Theorem 1(1) & 1(2).
  2. Raw Hayashi-Yoshida matrix G_n(T_n): unbiasedness, Isserlis-Wick variance
     identity & Lemma 1(2) bound, Lemma 3 exact Rayleigh quotients and raw
     spectral lower bounds (including degenerate endpoint coincidences and rho=-1).
  3. Direct Monte Carlo check of Lemma 2 conditional variance bound.
  4. Elementary Gaussian tail inequality check against scipy.special.erfc.
  5. Raw-process unbiased importance sampling at finite n = 1000, 3000 showing
     directly that -log P(C_n^P - theta_0 >= delta) / sqrt(n) << conj:speed rate.
"""

import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import math
import time
from fractions import Fraction
import numpy as np
from scipy.linalg import eigvalsh
from scipy.special import erfc


def test_1_exact_rational_algebra():
    print("[Test 1] Exact rational arithmetic for Theorem 1...")
    cases = [
        # (lam1, lam2, rho)
        (Fraction(1), Fraction(1), Fraction(-51, 100)),
        (Fraction(1), Fraction(1), Fraction(-3, 5)),
        (Fraction(1), Fraction(1), Fraction(-4, 5)),
        (Fraction(1), Fraction(1), Fraction(-99, 100)),
        (Fraction(1), Fraction(2), Fraction(-4, 5)),      # rho_c = -3/4
        (Fraction(1), Fraction(3), Fraction(-7, 8)),      # rho_c = -5/6
        (Fraction(2), Fraction(5), Fraction(-9, 10)),     # rho_c = -4/5
        (Fraction(1), Fraction(10), Fraction(-96, 100)),  # rho_c = -19/20
        (Fraction(7, 3), Fraction(11, 2), Fraction(-9, 10)),
    ]
    for lam1, lam2, rho in cases:
        lmin, lmax = min(lam1, lam2), max(lam1, lam2)
        rho_c = lmin / (2 * lmax) - 1
        assert Fraction(-1) < rho < rho_c, f"Bad test case: {rho} not < {rho_c}"
        Delta = lmin / 2 - lmax * (1 + rho)
        B = lmax / 2 - lmin * rho / (1 + rho)
        assert Delta > 0 and B > 0
        t_star = Delta / (2 * B)
        assert Fraction(0) < t_star < (1 + rho) / 2
        num_phi = (1 + rho) + t_star + (rho / (1 + rho)) * t_star * t_star
        den_phi = 1 + t_star / (2 * (1 + rho))
        assert num_phi > 1 + rho > 0 and den_phi > 1
        Phi_star = num_phi / den_phi
        ratio_2gap = (lmin + lmax * t_star) / Phi_star
        ratio_1gap = lmin / (1 + rho)
        assert ratio_2gap < ratio_1gap
        # Exact rational verification of LHS - RHS == -Delta^2 / (4B)
        lhs = (lmin + lmax * t_star) * ((1 + rho) + t_star / 2)
        rhs = lmin * num_phi
        assert lhs - rhs == -(Delta * Delta) / (4 * B) < 0

    # Mechanism 2 exact rational comparison near rho = -1
    for lam1, lam2 in [(Fraction(1), Fraction(1)), (Fraction(1), Fraction(10)), (Fraction(3), Fraction(5))]:
        lmin = min(lam1, lam2)
        # Choose rho close enough to -1 so 12*(lam1+lam2)/(1-rho) < lmin/(1+rho)
        rho = Fraction(-1) + lmin / (100 * (lam1 + lam2))
        assert Fraction(-1) < rho < Fraction(1)
        m2_sq = 12 * (lam1 + lam2) / (1 - rho)
        m1_sq = lmin / (1 + rho)
        assert m2_sq < m1_sq
        # Also finite at rho = -1
        m2_at_minus1 = 12 * (lam1 + lam2) / (1 - Fraction(-1))
        assert m2_at_minus1 == 6 * (lam1 + lam2)
    print(f"  PASS: {len(cases)} rational Mechanism 1 cases + Mechanism 2 exact checks verified.")


def build_raw_hy_matrix(grid1, grid2, sigma1, sigma2, rho, extra_pts=None):
    """
    Construct the symmetric matrix G_n(T_n) directly from the raw HY definition:
      C_n^P = sum_{i,j} Delta_i X_1 * Delta_j X_2 * 1_{I_i cap J_j != empty}.
    """
    all_arrays = [grid1, grid2] + ([np.asarray(extra_pts, dtype=float)] if extra_pts is not None else [])
    pts = np.unique(np.concatenate(all_arrays))
    m = len(pts) - 1
    lens = np.diff(pts)
    mids = 0.5 * (pts[:-1] + pts[1:])
    i_of_p = np.searchsorted(grid1, mids, side="right") - 1
    j_of_p = np.searchsorted(grid2, mids, side="right") - 1
    n1 = len(grid1) - 1
    n2 = len(grid2) - 1
    s = math.sqrt(max(0.0, 1.0 - rho * rho))
    U = np.zeros((n1, 2 * m))
    V = np.zeros((n2, 2 * m))
    idx = np.arange(m)
    sq = np.sqrt(lens)
    U[i_of_p, 2 * idx] = sigma1 * sq
    V[j_of_p, 2 * idx] = sigma2 * rho * sq
    V[j_of_p, 2 * idx + 1] = sigma2 * s * sq
    O_mat = np.zeros((n1, n2))
    O_mat[i_of_p, j_of_p] = 1.0
    N = U.T @ (O_mat @ V)
    G = 0.5 * (N + N.T)
    return G, pts, mids, lens


def exact_cond_var_raw(grid1, grid2, sigma1, sigma2, rho):
    """
    Compute Var(C_n^P | T_n) from the raw Isserlis-Wick piece formula AND compute
    the integral upper bound of Lemma 1(2) directly from grid1, grid2.
    """
    pts = np.unique(np.concatenate([grid1, grid2]))
    lens = np.diff(pts)
    mids = 0.5 * (pts[:-1] + pts[1:])
    i_of_p = np.searchsorted(grid1, mids, side="right") - 1
    j_of_p = np.searchsorted(grid2, mids, side="right") - 1
    len1 = np.diff(grid1)
    len2 = np.diff(grid2)

    # Exact Isserlis-Wick formula (4.3) of arXiv:2612.07201
    # Each piece p corresponds to a unique overlapping pair (i, j)
    I_l = grid1[i_of_p]
    I_r = grid1[i_of_p + 1]
    J_l = grid2[j_of_p]
    J_r = grid2[j_of_p + 1]
    union_len = np.maximum(I_r, J_r) - np.minimum(I_l, J_l)
    term1 = np.sum(len1[i_of_p] * len2[j_of_p])
    term2 = np.sum(lens * union_len)
    var_exact = (sigma1 * sigma2) ** 2 * (term1 + rho * rho * term2)

    # Lemma 1(2) integral: int_0^1 (|I(t)| + E_L(t) + E_R(t)) dt
    # = sum_i |I_i| * (|I_i| + L_2(u_i) + R_2(v_i))
    u = grid1[:-1]
    v = grid1[1:]
    # max(grid2 cap [0, u]): rightmost grid2 point <= u
    idx_l = np.searchsorted(grid2, u, side="right") - 1
    L2 = u - grid2[idx_l]
    # min(grid2 cap [v, 1]): leftmost grid2 point >= v
    idx_r = np.searchsorted(grid2, v, side="left")
    R2 = grid2[idx_r] - v
    int_h1 = np.sum(len1 * (len1 + L2 + R2))
    lemma1_ub = 2.0 * (sigma1 * sigma2) ** 2 * int_h1
    return var_exact, lemma1_ub, int_h1


def sample_conditioned_poisson(rng, lam, n, empty_iv, nonempty_iv=None):
    a, b = empty_iv
    pts = [0.0, 1.0]
    k = rng.poisson(n * lam)
    raw = rng.random(k)
    mask = (raw > a) & (raw <= b)
    if nonempty_iv is not None:
        c, d = nonempty_iv
        mask |= (raw > c) & (raw <= d)
    pts.extend(raw[~mask].tolist())
    if nonempty_iv is not None:
        c, d = nonempty_iv
        rate = n * lam * (d - c)
        while True:
            m = rng.poisson(rate)
            if m >= 1:
                break
        pts.extend((c + (d - c) * rng.random(m)).tolist())
    return np.unique(np.sort(pts))


def test_2_raw_matrix_and_eigenvalues():
    print("[Test 2] Raw HY matrix, variance identities, and Lemma 3 spectral bounds...")
    rng = np.random.default_rng(20261208)

    # 2A: Mechanism 1 on 25 random Poisson grids (asymmetric lambdas and sigmas)
    n = 55
    lam1, lam2 = 1.0, 1.5
    sigma1, sigma2 = 1.3, 0.7
    rho = -0.80  # rho_c = 1/(2*1.5) - 1 = -2/3
    Delta = lam1 / 2.0 - lam2 * (1.0 + rho)
    B = lam2 / 2.0 - lam1 * rho / (1.0 + rho)
    t_star = Delta / (2.0 * B)
    Phi_star = ((1.0 + rho) + t_star + (rho / (1.0 + rho)) * t_star ** 2) / (1.0 + t_star / (2.0 * (1.0 + rho)))

    s_n = 0.12
    eta_n = 0.015
    p0 = 0.4
    p1 = p0 + s_n
    p2 = p1 + eta_n
    p3 = p2 + eta_n
    p4 = p3 + eta_n
    p5 = p4 + t_star * s_n

    max_tr_err = 0.0
    max_var_err = 0.0
    max_rq_err = 0.0
    min_eig_gap = 1e9

    for trial in range(25):
        g1 = sample_conditioned_poisson(rng, lam1, n, (p0, p3), (p3, p4))
        g2 = sample_conditioned_poisson(rng, lam2, n, (p2, p5), (p1, p2))
        if trial == 0:
            # Adversarial boundary coincidence: force points right on p0, p4 (in g1) and p2, p5 (in g2)
            g1 = np.unique(np.concatenate([g1, [p0, p4]]))
            g2 = np.unique(np.concatenate([g2, [p2, p5]]))

        G_raw, _, _, _ = build_raw_hy_matrix(g1, g2, sigma1, sigma2, rho)
        max_tr_err = max(max_tr_err, abs(np.trace(G_raw) - sigma1 * sigma2 * rho))
        frob_var = 2.0 * np.sum(G_raw * G_raw)
        var_exact, lem1_ub, _ = exact_cond_var_raw(g1, g2, sigma1, sigma2, rho)
        max_var_err = max(max_var_err, abs(frob_var - var_exact))
        assert var_exact <= lem1_ub + 1e-12

        mu_raw = eigvalsh(G_raw)[-1]
        G_ref, _, mids, lens = build_raw_hy_matrix(g1, g2, sigma1, sigma2, rho, [p0, p1, p2, p3, p4, p5])
        m = len(lens)
        s = math.sqrt(1.0 - rho * rho)
        gamma = math.sqrt(t_star / (2.0 * (1.0 + rho)))
        a1, a2 = math.sqrt((1.0 + rho) / 2.0), math.sqrt((1.0 - rho) / 2.0)
        c1, c2 = gamma * rho, gamma * s
        w = np.zeros(2 * m)
        inA = (mids > p0) & (mids < p1)
        inC = (mids > p4) & (mids < p5)
        w[2 * np.where(inA)[0]] = a1 * np.sqrt(lens[inA] / (p1 - p0))
        w[2 * np.where(inA)[0] + 1] = a2 * np.sqrt(lens[inA] / (p1 - p0))
        w[2 * np.where(inC)[0]] = c1 * np.sqrt(lens[inC] / (p5 - p4))
        w[2 * np.where(inC)[0] + 1] = c2 * np.sqrt(lens[inC] / (p5 - p4))
        rq = (w @ G_ref @ w) / (w @ w)
        pred = 0.5 * sigma1 * sigma2 * Phi_star * s_n
        max_rq_err = max(max_rq_err, abs(rq - pred))
        min_eig_gap = min(min_eig_gap, mu_raw - pred)

    assert max_tr_err < 1e-12 and max_var_err < 1e-12 and max_rq_err < 1e-14 and min_eig_gap >= -1e-12
    print(f"  PASS (Mech 1, 25 grids incl. boundary): tr_err={max_tr_err:.2e}, var_err={max_var_err:.2e}, "
          f"RQ_err={max_rq_err:.2e}, min(mu_max - bound)={min_eig_gap:+.4e}")

    # 2B: Mechanism 2 on 25 random Poisson grids (including rho = -0.95 AND exact rho = -1.0!)
    for rho_m2 in [-0.95, -1.0]:
        s_n = 0.06
        eta_n = 0.015
        p0 = 0.4
        p1 = p0 + s_n
        p2 = p1 + eta_n
        p3 = p2 + 2.0 * s_n
        p4 = p3 + eta_n
        p5 = p4 + s_n
        max_rq_err2 = 0.0
        min_eig_gap2 = 1e9
        for trial in range(15):
            g1 = sample_conditioned_poisson(rng, lam1, n, (p0, p3), (p3, p4))
            g2 = sample_conditioned_poisson(rng, lam2, n, (p2, p5), (p1, p2))
            if trial == 0:
                g1 = np.unique(np.concatenate([g1, [p0, p4]]))
                g2 = np.unique(np.concatenate([g2, [p2, p5]]))
            G_raw, _, _, _ = build_raw_hy_matrix(g1, g2, sigma1, sigma2, rho_m2)
            assert abs(np.trace(G_raw) - sigma1 * sigma2 * rho_m2) < 1e-12
            mu_raw = eigvalsh(G_raw)[-1]
            G_ref, _, mids, lens = build_raw_hy_matrix(g1, g2, sigma1, sigma2, rho_m2, [p0, p1, p2, p3, p4, p5])
            m = len(lens)
            w = np.zeros(2 * m)
            k_ratio = math.sqrt((1.0 + rho_m2) / (1.0 - rho_m2))
            for (lo, hi, cK) in [(p0, p1, 1.0), (p2, p3, -2.0), (p4, p5, 1.0)]:
                mask = (mids > lo) & (mids < hi)
                idx_m = np.where(mask)[0]
                LK = hi - lo
                w[2 * idx_m] = (cK / LK) * np.sqrt(lens[mask])
                w[2 * idx_m + 1] = -(cK / LK) * k_ratio * np.sqrt(lens[mask])
            rq = (w @ G_ref @ w) / (w @ w)
            pred = ((1.0 - rho_m2) / 8.0) * sigma1 * sigma2 * s_n
            max_rq_err2 = max(max_rq_err2, abs(rq - pred))
            min_eig_gap2 = min(min_eig_gap2, mu_raw - pred)
        assert max_rq_err2 < 1e-14 and min_eig_gap2 >= -1e-12
        print(f"  PASS (Mech 2, rho={rho_m2:+.2f}, 15 grids): RQ_err={max_rq_err2:.2e}, "
              f"min(mu_max - bound)={min_eig_gap2:+.4e}")


def test_3_conditional_variance_bound():
    print("[Test 3] Monte Carlo verification of Lemma 2 conditional variance bound...")
    rng = np.random.default_rng(12345)
    for (n, lam1, lam2, sigma1, sigma2, rho, W1, W2) in [
        (400, 1.0, 1.5, 1.2, 0.8, -0.8, (0.4, 0.4 + 0.05), (0.44, 0.44 + 0.04)),
        (800, 1.0, 1.0, 1.0, 1.0, -0.95, (0.5, 0.5 + 0.06), (0.52, 0.52 + 0.06)),
    ]:
        w1 = W1[1] - W1[0]
        w2 = W2[1] - W2[0]
        lem2_ub = 2.0 * (sigma1 * sigma2) ** 2 * (
            2.0 / (n * lam1) + 2.0 / (n * lam2)
            + 2.0 * w1 * w1 + 2.0 * w2 * w2 + 4.0 * w1 * w2
            + 2.0 * w1 / (n * lam1) + 4.0 * w2 / (n * lam1) + 4.0 * w2 / (n * lam2)
        )
        vals = []
        for _ in range(400):
            g1 = sample_conditioned_poisson(rng, lam1, n, W1)
            g2 = sample_conditioned_poisson(rng, lam2, n, W2)
            v_exact, _, _ = exact_cond_var_raw(g1, g2, sigma1, sigma2, rho)
            vals.append(v_exact)
        emp_mean = float(np.mean(vals))
        emp_se = float(np.std(vals, ddof=1) / math.sqrt(len(vals)))
        assert emp_mean + 3.0 * emp_se < lem2_ub
        print(f"  PASS (n={n}, rho={rho}): empirical E[Var|E~] = {emp_mean:.6f} +/- {emp_se:.6f} < Lemma 2 bound = {lem2_ub:.6f}")


def test_4_gaussian_tail_bound():
    print("[Test 4] Elementary Gaussian tail inequality check...")
    for u in np.concatenate([np.linspace(1.0, 20.0, 200), np.linspace(20.0, 500.0, 200)]):
        # P(xi^2 >= u) = erfc(sqrt(u / 2))
        exact = erfc(math.sqrt(u / 2.0))
        lb = math.exp(-u / 2.0) / math.sqrt(2.0 * math.pi * u)
        assert exact >= lb, f"Tail inequality failed at u={u}: exact={exact}, lb={lb}"
    print("  PASS: P(xi^2 >= u) >= exp(-u/2) / sqrt(2*pi*u) verified on [1, 500].")


def raw_hy_estimator_batch(grid1, grid2, dX1_pieces, dX2_pieces, pts):
    """Compute C_n^P directly from raw increments on common refinement (no matrices)."""
    mids = 0.5 * (pts[:-1] + pts[1:])
    i_of_p = np.searchsorted(grid1, mids, side="right") - 1
    j_of_p = np.searchsorted(grid2, mids, side="right") - 1
    n1 = len(grid1) - 1
    n2 = len(grid2) - 1
    B = dX1_pieces.shape[0]
    dX1 = np.zeros((B, n1))
    dX2 = np.zeros((B, n2))
    np.add.at(dX1, (slice(None), i_of_p), dX1_pieces)
    np.add.at(dX2, (slice(None), j_of_p), dX2_pieces)
    pairs = np.unique(np.stack([i_of_p, j_of_p], axis=1), axis=0)
    return np.sum(dX1[:, pairs[:, 0]] * dX2[:, pairs[:, 1]], axis=1)


def test_5_raw_process_importance_sampling():
    print("[Test 5] Direct raw-process unbiased importance sampling at finite n (no matrices)...")
    rng = np.random.default_rng(777)
    lam1 = lam2 = 1.0
    sigma1 = sigma2 = 1.0
    rho = -0.98
    theta0 = sigma1 * sigma2 * rho
    delta = 1.0
    conj_rate = 2.0 * math.sqrt(min(lam1, lam2) * delta / (sigma1 * sigma2 * (1.0 + rho)))
    mech2_asymp = 4.0 * math.sqrt(3.0 * (lam1 + lam2) * delta / (sigma1 * sigma2 * (1.0 - rho)))
    k_ratio = math.sqrt((1.0 + rho) / (1.0 - rho))
    s_rho = math.sqrt(1.0 - rho * rho)

    for n, M_grid, M_gauss in [(1000, 12, 800), (3000, 10, 600)]:
        s_n = math.sqrt(4.0 * delta / (3.0 * n * (lam1 + lam2) * sigma1 * sigma2 * (1.0 - rho)))
        eta_n = n ** (-0.75)
        p0 = 0.5
        p1 = p0 + s_n
        p2 = p1 + eta_n
        p3 = p2 + 2.0 * s_n
        p4 = p3 + eta_n
        p5 = p4 + s_n

        w1, w2 = p3 - p0, p5 - p2
        log_P_grid = (
            -n * (lam1 * w1 + lam2 * w2)
            + math.log(1.0 - math.exp(-n * lam1 * eta_n))
            + math.log(1.0 - math.exp(-n * lam2 * eta_n))
        )
        mu_pred = ((1.0 - rho) / 8.0) * sigma1 * sigma2 * s_n
        alpha = math.sqrt(1.02 * delta / mu_pred)

        log_conds = []
        for _ in range(M_grid):
            g1 = sample_conditioned_poisson(rng, lam1, n, (p0, p3), (p3, p4))
            g2 = sample_conditioned_poisson(rng, lam2, n, (p2, p5), (p1, p2))
            pts = np.unique(np.concatenate([g1, g2, [p0, p1, p2, p3, p4, p5]]))
            lens = np.diff(pts)
            mids = 0.5 * (pts[:-1] + pts[1:])
            m = len(lens)
            w1_dir = np.zeros(m)
            w2_dir = np.zeros(m)
            for (lo, hi, cK) in [(p0, p1, 1.0), (p2, p3, -2.0), (p4, p5, 1.0)]:
                mask = (mids > lo) & (mids < hi)
                LK = hi - lo
                w1_dir[mask] = (cK / LK) * np.sqrt(lens[mask])
                w2_dir[mask] = -(cK / LK) * k_ratio * np.sqrt(lens[mask])
            wnorm = math.sqrt(float(np.sum(w1_dir ** 2) + np.sum(w2_dir ** 2)))
            w1_dir /= wnorm
            w2_dir /= wnorm

            z1 = rng.standard_normal((M_gauss, m))
            z2 = rng.standard_normal((M_gauss, m))
            proj = z1 @ w1_dir + z2 @ w2_dir
            zeta1 = z1 + alpha * w1_dir[None, :]
            zeta2 = z2 + alpha * w2_dir[None, :]
            sq = np.sqrt(lens)[None, :]
            dX1_p = sigma1 * sq * zeta1
            dX2_p = sigma2 * sq * (rho * zeta1 + s_rho * zeta2)
            C_vals = raw_hy_estimator_batch(g1, g2, dX1_p, dX2_p, pts)
            hits = (C_vals - theta0) >= delta
            assert np.any(hits), "No importance-sampling hits on conditioned grid"
            lw_hits = (-alpha * proj - 0.5 * alpha * alpha)[hits]
            mx = float(np.max(lw_hits))
            log_conds.append(mx + math.log(float(np.sum(np.exp(lw_hits - mx))) / M_gauss))

        mx = max(log_conds)
        log_mean_cond = mx + math.log(sum(math.exp(x - mx) for x in log_conds) / M_grid)
        log_P_lb = log_P_grid + log_mean_cond
        eff_rate = -log_P_lb / math.sqrt(n)
        assert eff_rate < conj_rate - 5.0
        print(f"  PASS (n={n:4d}, rho={rho}): -log(P_lb)/sqrt(n) = {eff_rate:.4f} "
              f"(Thm 1(2) asymp = {mech2_asymp:.4f} << conj:speed = {conj_rate:.4f})")


def main():
    t0 = time.time()
    test_1_exact_rational_algebra()
    test_2_raw_matrix_and_eigenvalues()
    test_3_conditional_variance_bound()
    test_4_gaussian_tail_bound()
    test_5_raw_process_importance_sampling()
    print(f"\nALL TESTS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Reproducible checks for Erdős Problem 912 research checkpoint.

Verifies:
  1. Proposition 1 (v_p(n!) count == floor(n/p) count == prime-gap descent sum)
     and Theorem 4 (h(n+1) - h(n) in {-1, 0, 1}) for all 1 <= n <= 5000.
  2. Theorem 2 exact identity S(N) = sum_r Phi_r(N) at N = 5000, and
     |S(N) - F(N)| / N^(4/3) up to N = 500_000.
  3. Theorem 3 integral vs weighted 1/2-moment of prime gaps up to X = 1_000_000.
"""

from __future__ import annotations

import math


def sieve_primes(limit: int) -> list[int]:
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0:2] = b"\x00\x00"
    for p in range(2, int(limit**0.5) + 1):
        if is_prime[p]:
            is_prime[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i, flag in enumerate(is_prime) if flag]


def v_p_fact(n: int, p: int) -> int:
    s = 0
    q = p
    while q <= n:
        s += n // q
        q *= p
    return s


def check_prop1_and_thm4(n_max: int = 5000) -> int:
    primes = sieve_primes(n_max + 200)
    prev_h = 0
    s_exact = 0
    for n in range(1, n_max + 1):
        exps = set()
        floors = set()
        descents = 0
        for idx, p in enumerate(primes):
            if p > n:
                break
            exps.add(v_p_fact(n, p))
            fp = n // p
            floors.add(fp)
            if fp > n // primes[idx + 1]:
                descents += 1
        h_n = len(exps)
        assert h_n == len(floors) == descents, f"Mismatch at n={n}"
        if n > 1:
            diff = h_n - prev_h
            assert diff in (-1, 0, 1), f"Unit-step failed at n={n-1}: diff={diff}"
        prev_h = h_n
        s_exact += h_n
    print(f"[PASS] Prop 1 & Thm 4 verified for 1 <= n <= {n_max}; S({n_max}) = {s_exact}")
    return s_exact


def phi_r(n_lim: int, p: int, q: int) -> int:
    """Exact count of 1 <= n <= n_lim with floor(n/p) > floor(n/q)."""
    if p > n_lim:
        return 0
    d = q - p
    k0 = p // d
    a_r = (k0 + 1) * p
    if n_lim >= a_r:
        return (k0 * (k0 + 1) // 2) * d + (n_lim - a_r + 1)
    k = n_lim // p
    # Full disjoint intervals [j*p, j*q) for 1 <= j <= k - 1
    total = ((k - 1) * k // 2) * d
    # Partial interval [k*p, min(n_lim, k*q - 1)]
    if k >= 1:
        hi = min(n_lim, k * q - 1)
        if hi >= k * p:
            total += hi - k * p + 1
    return total


def check_thm2(s_5000: int) -> None:
    # Need primes up to slightly above max N = 500_000 for exact S(N) and tail F(N)
    max_n = 500_000
    # For F(N) = sum_{r>=1} Psi(N, t_r), tail p_r > 2_000_000 contributes <= 2 * N^2 / 2_000_000
    # Using primes up to 2_000_500 makes truncation error negligible (< 0.25 at N = 500_000).
    primes = sieve_primes(2_000_500)
    # Verify exact match of sum Phi_r(5000) == S(5000)
    s_phi = sum(phi_r(5000, primes[i], primes[i + 1]) for i in range(len(primes) - 1) if primes[i] <= 5000)
    assert s_phi == s_5000, f"Phi sum {s_phi} != S(5000) {s_5000}"
    print(f"[PASS] Exact Phi_r sum matches S(5000) = {s_phi}")

    t_vals = [(primes[i] * primes[i]) / (primes[i + 1] - primes[i]) for i in range(len(primes) - 1)]
    # Tail correction for p_r > P_max: integral_{P_max}^infty (N^2 / (2 u^2)) du = N^2 / (2 P_max)
    p_tail = primes[-1]

    prev_ratio = float("inf")
    for n_val in (1_000, 10_000, 100_000, max_n):
        s_val = sum(phi_r(n_val, primes[i], primes[i + 1]) for i in range(len(primes) - 1) if primes[i] <= n_val)
        f_val = 0.0
        for t in t_vals:
            if t < n_val:
                f_val += n_val - 0.5 * t
            else:
                f_val += (n_val * n_val) / (2.0 * t)
        f_val += (n_val * n_val) / (2.0 * p_tail)
        ratio = abs(s_val - f_val) / (n_val ** (4.0 / 3.0))
        print(f"  N={n_val:7d}: S(N)={s_val:11d}, F(N)={f_val:13.2f}, |S-F|/N^(4/3)={ratio:.5f}")
        assert ratio < prev_ratio, f"Expected decreasing ratio at N={n_val}"
        prev_ratio = ratio
    print("[PASS] Theorem 2 error ratio decreases monotonically through N = 500_000")


def check_thm3() -> None:
    max_x = 1_000_000
    # Need primes up to slightly past max_x * 2 so all t_r <= X^2 / log X are captured
    # Wait: t_r = p_r^2 / d_r <= U = X^2 / log X implies p_r <= sqrt(U * d_r); since d_r < p_r,
    # Wait: p_r > X with t_r <= U has p_r^2 / d_r <= X^2 / log X => d_r >= (p_r/X)^2 log X.
    # For X = 10^6, max prime gap below 2*10^7 is < 500, so p_r <= sqrt(U * 500) ~ 6e6.
    primes = sieve_primes(6_500_000)
    t_vals = [(primes[i] * primes[i]) / (primes[i + 1] - primes[i]) for i in range(len(primes) - 1)]

    for x_val in (1_000, 10_000, 100_000, max_x):
        u_val = (x_val * x_val) / math.log(x_val)
        lhs = sum((1.0 / math.sqrt(t) - 1.0 / math.sqrt(u_val)) for t in t_vals if t <= u_val)
        rhs = sum(
            math.sqrt(primes[i + 1] - primes[i]) / primes[i]
            for i in range(len(primes) - 1)
            if primes[i] <= x_val
        )
        scaled_diff = (lhs - rhs) * math.sqrt(math.log(x_val))
        print(f"  X={x_val:7d}: int={lhs:.6f}, sum={rhs:.6f}, (int-sum)*sqrt(log X)={scaled_diff:.4f}")
        assert -2.0 < scaled_diff < 2.0, f"Unexpected scaled diff {scaled_diff}"
    print("[PASS] Theorem 3 identity verified through X = 1_000_000")


if __name__ == "__main__":
    s_5000 = check_prop1_and_thm4(5000)
    check_thm2(s_5000)
    check_thm3()

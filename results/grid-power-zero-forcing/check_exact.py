#!/usr/bin/env python3
"""Exact checks for the grid-power zero forcing theorem, using only the standard library.

matrix  Work in F_p with p = 1 mod 4*ell. Replace exp(pi*i/(2*ell)) by an element of
        order 4*ell and choose random weights. The recurrence of the monic orthogonal
        polynomials gives a tridiagonal matrix with the prescribed spectrum. It is
        diagonally similar to the symmetric Jacobi matrix over an extension field, so
        both have the same rank and the same zero pattern. An entry that is nonzero
        mod p is a nonzero rational function of the weights in characteristic zero.
force   Exhaust all vertex sets with fewer than min(b, ell)*k elements.

Usage: check_exact.py matrix ELL [ELL ...] | force B ELL K [B ELL K ...]
"""
import random
import sys
from itertools import combinations


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def field(order):
    p = (1 << 61) // order * order + 1
    while not is_prime(p):
        p += order
    primes = [q for q in range(2, order + 1) if order % q == 0 and is_prime(q)]
    a = 2
    while True:
        z = pow(a, (p - 1) // order, p)
        if all(pow(z, order // q, p) != 1 for q in primes):
            return p, z
        a += 1


def mul(A, B, p):
    cols = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c) if x and y) % p for c in cols] for r in A]


def rank(A, p):
    A, r = [row[:] for row in A], 0
    for c in range(len(A)):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        for i in range(r + 1, len(A)):
            if A[i][c]:
                m = A[i][c] * inv % p
                A[i] = [(x - m * y) % p for x, y in zip(A[i], A[r])]
        r += 1
    return r


def jacobi(nodes, weights, p):
    """Tridiagonal matrix of x acting on the monic orthogonal polynomials."""
    n = len(nodes)
    T = [[0] * n for _ in range(n)]
    prev, cur, old = [0] * n, [1] * n, None
    for r in range(n):
        norm = sum(w * c * c for w, c in zip(weights, cur)) % p
        assert norm
        alpha = sum(w * x * c * c for w, x, c in zip(weights, nodes, cur)) * pow(norm, -1, p) % p
        beta = norm * pow(old, -1, p) % p if r else 0
        T[r][r] = alpha
        if r:
            T[r - 1][r], T[r][r - 1] = beta, 1
        prev, cur = cur, [((x - alpha) * c - beta * q) % p for x, c, q in zip(nodes, cur, prev)]
        old = norm
    assert not any(cur)
    return T


def matrix(ell):
    p, z = field(4 * ell)
    half = pow(2, -1, p)
    cos = lambda t: (pow(z, t % (4 * ell), p) + pow(z, -t % (4 * ell), p)) * half % p
    nodes = [cos(2 * r - 1) for r in range(1, ell + 1)]
    assert len(set(nodes)) == ell
    rng, cases = random.Random(3202 + ell), 0
    for b in range(1, ell + 1):
        n = b * ell
        Tb = jacobi(nodes[:b], [rng.randrange(1, p) for _ in range(b)], p)
        Tl = jacobi(nodes, [rng.randrange(1, p) for _ in range(ell)], p)
        X = [[Tb[i // ell][j // ell] if i % ell == j % ell else 0 for j in range(n)] for i in range(n)]
        Y = [[Tl[i % ell][j % ell] if i // ell == j // ell else 0 for j in range(n)] for i in range(n)]
        XX, XY, YY = mul(X, X, p), mul(X, Y, p), mul(Y, Y, p)
        assert XY == mul(Y, X, p)
        for parity in (0, 1):
            if parity:
                M = [[(x - y) % p for x, y in zip(r, s)] for r, s in zip(X, Y)]
            else:
                M = [[int(i == j) for j in range(n)] for i in range(n)]
            for k in range(1, ell):
                if k % 2 != parity:
                    continue
                if k > 1:
                    s = k - 1
                    c = cos(2 * s)
                    s2 = (1 - c * c) % p
                    Q = [[(XX[i][j] - 2 * c * XY[i][j] + YY[i][j] - (s2 if i == j else 0)) % p
                          for j in range(n)] for i in range(n)]
                    M = mul(M, Q, p)
                for i in range(n):
                    for j in range(n):
                        d = abs(i // ell - j // ell) + abs(i % ell - j % ell)
                        if d:
                            assert (M[i][j] != 0) == (d <= k), (b, ell, k, i, j)
                assert n - rank(M, p) == b * k, (b, ell, k)
                cases += 1
    print(f"matrix ell={ell} p={p} cases={cases} support and nullity bk exact")


def force(b, ell, k):
    n = b * ell
    adj = [sum(1 << v for v in range(n) if v != u
               and abs(u // ell - v // ell) + abs(u % ell - v % ell) <= k) for u in range(n)]
    full = (1 << n) - 1

    def closes(black):
        while True:
            start = black
            for u in range(n):
                if black >> u & 1:
                    w = adj[u] & ~black
                    if w and not w & (w - 1):
                        black |= w
            if black == full:
                return True
            if black == start:
                return False

    target = min(b, ell) * k
    # Any superset of a forcing set forces, so size target-1 covers all smaller sizes.
    tried = 0
    for c in combinations(range(n), target - 1):
        tried += 1
        assert not closes(sum(1 << v for v in c)), (b, ell, k, c)
    first = sum(1 << v for v in range(n) if (v % ell if b <= ell else v // ell) < k)
    assert bin(first).count("1") == target and closes(first)
    print(f"force b={b} ell={ell} k={k} Z={target} sets excluded={tried}")


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[2:]]
    if sys.argv[1] == "matrix":
        for ell in args:
            matrix(ell)
    else:
        for i in range(0, len(args), 3):
            force(*args[i:i + 3])

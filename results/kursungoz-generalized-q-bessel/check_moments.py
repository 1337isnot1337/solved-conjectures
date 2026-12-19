"""Optional regression test for MOMENTS.md. Compare with exact coefficient arrays.

Enumerate all profiles of weight 1 to 18. The proof for general weights
uses the identities in MOMENTS.md and the inequalities in check_algebra.py.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Assertions are required")


@cache
def partitions(n, t=1):
    return (
        [()]
        if n == 0
        else [(a,) + b for a in range(t, n + 1) for b in partitions(n - a, a)]
    )


@cache
def C(A):
    """Build (1) with running sums for the box products."""
    if not A:
        return [1]
    N = sum(A)
    B = [0]
    for a in set(A):
        child = list(A)
        child.remove(a)
        D = C(tuple(child))
        for l in range(N - a + 1, N):
            r = 0
            P = []
            for i in range(len(D) + l - 1):
                r += (D[i] if i < len(D) else 0) - (D[i - l] if i >= l else 0)
                P.append(r)
            D = P
        B += [0] * (len(D) - len(B))
        for j, z in enumerate(D):
            B[j] += z
    return B


def W2(a, b):
    return F(a * b, a + b) ** 2


def W3(a, b, c):
    return F(4 * (a * b * c) ** 2, (a + b) * (a + c) * (b + c) * (a + b + c))


def U(a, b):
    return F(a * b, a + b)


def T(a, b, c):
    return F(2 * a * b * c, a + b + c)


@cache
def dK(A):
    """Cubic contribution of a set of 2, 3 or 4 indices.

    For four indices use literal enumeration of labelled spanning trees.
    """
    if len(A) == 2:
        a, b = A
        return F((a * b * (a - b)) ** 2, 12 * (a + b) ** 3)
    if len(A) == 3:
        L = [U(*j) for j in combinations(A, 2)]
        return T(*A) * sum(L) - (sum(L) ** 3 - sum(t**3 for t in L)) / 3
    assert len(A) == 4
    r = -F(6 * prod(A), sum(A))
    edges = list(combinations(range(4), 2))
    for i, a in enumerate(A):
        B = A[:i] + A[i + 1 :]
        r += T(*B) * sum(U(a, b) for b in B)
    for tree in combinations(edges, 3):
        deg = Counter(i for edge in tree for i in edge)
        if len(deg) < 4:
            continue
        r -= (2 if 3 in deg.values() else 1) * prod(U(A[i], A[j]) for i, j in tree)
    return r


@cache
def mc(A):
    """Mean, variance and cubic log coefficient from the integer array."""
    P = C(A)
    total = sum(P)
    m = F(sum(i * h for i, h in enumerate(P)), total)
    v = sum((i - m) ** 2 * h for i, h in enumerate(P)) / total
    k = sum((i - m) ** 3 * h for i, h in enumerate(P)) / total / 6
    return m, v, k


@cache
def general_count(A):
    """Kernel G in (M10)."""
    a, b, c = A
    return F(1, 3) * (F(1, a) + F(1, b) + F(1, c)) - F(
        24 * a * b * c, (a + b) * (b + c) * (a + c) * (a + b + c)
    )


def check(A):
    N = sum(A)
    m = len(A)
    p = N - m
    B = C(A)
    mu, V, K = mc(A)
    assert sum(B) * prod(
        h**c * factorial(c) for h, c in Counter(A).items()
    ) == factorial(N)
    assert len(B) == 1 + sum(comb(a - 1, 2) for a in A) + sum(
        (b - 1) * a for a, b in combinations(A, 2)
    )
    V0 = F(2 * N**3 + 3 * N**2 - 5 * N, 72) - sum(F(a * a - 1, 12) for a in A)
    V0 -= sum(W2(*j) for j in combinations(A, 2))
    V0 -= sum(W3(*j) for j in combinations(A, 3))
    assert V0 == V  # (M1)
    K0 = sum(dK(j) for l in (2, 3, 4) for j in combinations(A, l))
    assert K0 == K
    if not p:
        return 0
    t = F(1, p)
    beta = F(p, N)
    alpha = 1 - beta
    R = F(36, p * N**2) * V
    R0 = 1 - beta**2 * t * (1 + 7 * t) / 2
    assert R >= 1 - t and R <= 6
    assert 0 <= K <= N * (V - F((p - 1) * N**2, 36)) / 20
    weights = {b: F(b * c, N) for b, c in Counter(A).items()}
    G = sum(
        general_count(tuple(sorted(j))) * prod(weights[b] for b in j)
        for j in product(weights, repeat=3)
    )
    assert R >= R0 + G / beta
    for a in weights:
        temp = list(A)
        temp.remove(a)
        ch = tuple(temp)
        mc0, Vc, Kc = mc(ch)
        z = F(1, a)
        y = F(a, N)
        u = 1 - y
        d = a - 1
        L = F(sum((N - i) ** 2 - 1 for i in range(1, a)), 12 * N**2)
        D = (V - Vc) / N**2 - L
        B = (K - Kc) / N**3
        delta = (mc0 + F(sum(N - i - 1 for i in range(1, a)), 2) - mu) / N
        assert F(-4, 100) <= D <= F(1, 12)
        cap = [0, 172, 267, 340, 458, 552, 608, 640, 660, 878][min(9, a)]
        assert 0 <= B <= F(cap, 100000)
        assert a != 1 or B <= F(104, 10000) * beta
        h = sum(F((b - 1) * (b - 2), p * (a + b)) for b in A)
        loss = (h + 2 * z) / ((1 + z) * (1 + 2 * z))

        def x(b, a=a):
            return F(a, a + b)

        s0 = 1 / (1 + z)
        s = sum(weights[b] * x(b) for b in weights)
        gap = (alpha + z) * loss - z * s0
        assert s == delta + F(1, 2) == s0 - beta * loss
        M = sum(weights[b] * (x(b) - s) ** 2 / (1 - x(b)) for b in weights)
        var = sum(weights[b] * (x(b) - s) ** 2 for b in weights)
        assert M == beta * (1 - s) * gap / z and var <= min(M, s * beta * loss)
        assert B <= (delta**2 + var) / 6
        # Kernel identities and bounds in (M7) to (M9).
        EH = sum(
            weights[b]
            * weights[c]
            * F(2 * b * c * a * a, (a + b) * (a + c) * (b + c) * (a + b + c))
            for b, c in product(weights, repeat=2)
        )

        def H(x):
            return x * x * (1 - x) / (2 - x)

        def bias(x):
            return x * (1 - x) ** 2 * (2 * x - 1) / ((2 - x) * (1 + x))

        assert D == F(1, 12) - EH + y * sum(weights[b] * bias(x(b)) for b in weights)
        assert H(s) - M / (2 - s) ** 2 <= EH <= min(F(172, 1000) * s, H(s) + var)
        C0 = H(s0)
        term = C0 * u + min(F(192, 1000), F(5, 4) * z) * (delta - (1 - z) * u * s0 / 2)
        assert D <= (1 - y * y) / 12 - max(term, 0) ** 2 / C0
        Cp = max(alpha, z * (1 + alpha) / (1 + z))
        t0 = max(0, 1 - beta * (2 - h))
        assert G / beta >= max(
            gap * (alpha + z) / (2 * Cp), t0 * (F(4, 5) + (F(1, 5) + h) * t0)
        )
        # Cross-check the formula for X used by certificate F.
        X = (
            F(2, 5) * D
            + F(3, 5) * (F(p, 36) - F(p - d, 36) * u * u - L)
            + F(11, 50) * L
        )
        assert (
            X
            == F(2, 5) * D
            + F(3, 5) * F((2 - y) * (F(a * p, N) - d) + F(d * (a + 6), 2 * N**2), 36)
            + F(11, 50) * L
        )
    return len(weights)


if __name__ == "__main__":
    np = nb = 0
    for n in range(1, 19):
        for A in partitions(n):
            nb += check(A)
            np += 1
    assert (np, nb) == (1596, 4564)
    print(np, "profiles", nb, "positive-excess distinct branches passed through N=18")

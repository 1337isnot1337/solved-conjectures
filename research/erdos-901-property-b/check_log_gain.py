"""Exact finite checks for the Property B logarithmic gain argument.

Use the Fano plane and illustrative cut, mark and query probabilities.
These checks exercise finite identities, not the asymptotic tail estimates.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations

V = frozenset(range(7))
H = [frozenset((i, (i + 1) % 7, (i + 3) % 7)) for i in V]
n, m = len(H[0]), len(H)
q, d = Q(2, 5), Q(1, 5)


def subsets(space):
    for size in range(len(space) + 1):
        yield from map(frozenset, combinations(space, size))


def mass(subset, space, prob):
    return prob ** len(subset) * (1 - prob) ** len(space - subset)


def pivotal(F, y):
    outside = V - F
    a = n - 1

    def active(early):
        return {v: E - F for E in H for v in F
                if E & F == {v} and E - F <= early}

    g = f = dg = df = first = second = deficit = correction = Q(0)
    for early in subsets(outside):
        C = active(early)
        z = len(C)
        counts = [z - len(active(early - {x})) for x in early]
        u, v = sum(counts), sum(x * x for x in counts)
        gap = a * z * z - v
        assert sum(len(A - B) for A in C.values() for B in C.values()) <= gap
        assert u <= a * z
        w = mass(early, outside, y)
        dw = w * (len(early) / y - len(outside - early) / (1 - y))
        g += w * z
        f += w * z * z
        dg += dw * z
        df += dw * z * z
        first += w * u
        second += w * (2 * z * u - v)
        deficit += w * gap
        correction += w * 2 * z * (a * z - u)
    assert y * dg == first and y * df == second
    assert deficit == y * df - a * f + correction
    assert deficit <= y * df - a * f + 2 * n * (a * g - y * dg)


def histories(y, early=frozenset(), late=frozenset(), prob=Q(1)):
    free = V - early - late
    Y = {F: Q(0) if F & early else (1 - y) ** (-len(F & late)) for F in H}
    S = 1 + sum(Y.values()) / m
    mu = {F: z / (m * S) for F, z in Y.items()}
    assert sum(mu.values()) == 1 - 1 / S
    for v in sorted(free):
        if sum(mu[F] for F in H if v in F) > d:
            yield from histories(y, early | {v}, late, prob * y)
            yield from histories(y, early, late | {v}, prob * (1 - y))
            return
    assert all(sum(mu[F] for F in H if v in F) <= d for v in free)
    yield early, late, free, prob, Y, S


def coupling(E, F, early, free, y, first):
    pivot = E & F
    # Direct law given the history, including the probability of the first bullet.
    direct = {}
    for U in subsets(free):
        if F & (early | U) or not E - F <= early | U:
            continue
        other = V - early - U - pivot
        for T in subsets(other):
            direct[U, T] = mass(U, free, y) * q * mass(T, other, q)
    assert sum(direct.values()) == first
    if not first:
        return False

    # In the planted law T records all marks other than the forced pivot.
    planted = defaultdict(Q)
    for base in subsets(free - E):
        U = ((free & E) | base) - F
        other = V - early - U - pivot
        for T in subsets(other):
            planted[U, T, base & F] += mass(base, free - E, y) * mass(T, other, q)
    discarded = (free & F) - E
    assert sum(planted.values()) == 1
    for (U, T), w in direct.items():
        for K in subsets(discarded):
            assert first * planted[U, T, K] == w * mass(K, discarded, y)
    return bool(discarded)


def exposure(y):
    total = Q(0)
    bounds = defaultdict(Q)
    tested = 0
    for early, late, free, prob, Y, S in histories(y):
        total += prob
        for E in H:
            X = Q(0) if E & late else y ** (-len(E & early))
            bounds[E] += prob * X * S
            for F in H:
                if len(E & F) == 1 and E & F <= free:
                    first = y ** (n - 1) * (1 - y) ** n * q * X * Y[F]
                    tested += coupling(E, F, early, free, y, first)
    assert total == 1 and all(bounds[E] <= 2 for E in H)
    assert tested > 0
    return tested


def powers():
    # Exponents of log n after removing the powers of n.
    M2, k, mesh, strip = -Q(19, 20), -Q(3, 50), -Q(3, 50), Q(47, 50)
    r, degree, cap = -Q(3, 4), Q(57, 100), -Q(1, 4)
    grid = 1 - mesh
    assert M2 + strip < 0 and M2 + 1 + max(k, mesh) < 0
    assert M2 - mesh < 2 * k + r
    assert 2 * (k + degree) > 1 and k + strip > 0
    assert M2 / 2 < cap < strip - 1
    small, large = degree - 1 - k, r + degree
    assert grid + M2 - k + max(small, large) == -Q(1, 100)


if __name__ == "__main__":
    powers()
    count = 0
    for cut in (Q(2, 5), Q(1, 2), Q(3, 5)):
        for edge in H:
            pivotal(edge, cut)
        count += exposure(cut)
    print("Exact pivotal, exposure, coupling and exponent checks passed.")
    print(f"{count} positive history/pair cases with discarded indicators.")

"""Finite checks of the proof for A-A, using only Python's standard library."""

from itertools import combinations, product
from math import isqrt
from random import Random


def distances(p, points):
    return {min((a - b) % p, (b - a) % p) for a, b in combinations(points, 2)}


def collision():
    B = {-3, -2, -1, 1, 2, 3}
    expected = {1, 2, 3, 4, 5, 6, 8, 9, 10}
    for X in (B, B - {1}):
        assert distances(29, X | {7}) == expected
    print("Checked the collision modulo 29.")


def check(m, e, k, M, X):
    N = 2 * m + e
    p = 2 * N + 1
    r = N + k + 1 - 2 * M
    R = r - k
    assert M > r >= 2 * k and M <= m - k < M + r
    S = {x - M for x in X if x < M + r}
    V = {x for x in X if M + r <= x < 2 * M}
    U = {x - 2 * M for x in X if x >= 2 * M}
    H = {u if u < R else 2 * R - 1 - u for u in U}
    Z = S | {u - s for u in U for s in S if u >= s}
    predicted = {M + z for z in Z} | V | {2 * M + h for h in H}
    actual = distances(p, X | {0})
    assert predicted == {d for d in actual if d >= M}
    assert (m - k in X or N + k in X) == (m - k - M in S or r - 1 in U)
    if X and min(X) > m and max(X) <= N:
        assert {d for d in actual if d > m} == X


def decompositions():
    count = 0
    # Equation (5) only needs M>r and the placement of the endpoints.
    # Use narrower strips for full enumeration, then the proof's exact strips.
    for (m, k), e in product(((6, 0), (7, 0), (8, 1), (11, 2)), (0, 1)):
        M = m - k
        interval = range(m - k, 2 * m + e + k + 1)
        for mask in range(1 << len(interval)):
            X = {x for j, x in enumerate(interval) if mask >> j & 1}
            check(m, e, k, M, X)
            count += 1
    print(f"Exhaustive interval inputs checked: {count}.")
    rng = Random(1480)
    count = 0
    for e, k in product((0, 1), (1, 2, 3)):
        m = 40 * k + 5
        for _ in range(80):
            X = {x for x in range(m - k, 2 * m + e + k + 1) if rng.getrandbits(1)}
            check(m, e, k, m - 12 * k, X)
            count += 1
    print(f"Inputs with the full boundary width checked: {count}.")


def overlaps():
    count = 0
    for p in range(103, 252):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        # Test a regime slightly above half the group order.
        b = 51 * p // 100
        for d in range(2, p - 1):
            image = {d * i % p for i in range(b)}
            n = len(image.intersection(range(b)))
            for j in range(p):
                assert 10 * n <= 9 * b
                n += ((j + b) % p in image) - (j in image)
                count += 1
    print(f"Long progression overlaps checked: {count}.")


if __name__ == "__main__":
    collision()
    decompositions()
    overlaps()

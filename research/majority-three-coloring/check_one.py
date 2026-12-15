"""Exact certificate for ONE.md. Python 3.8+, no third-party dependencies."""

from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path

K, M, D, B = 21, 10**9, 260, 160
if not __debug__:
    raise SystemExit("Run with assertions enabled")


def read_weights():
    data = Path(__file__).with_name("one-weights.txt").read_text().split()
    it = iter(map(int, data))
    W = [[0] * (3 * K) for _ in range(3 * K)]
    for u in range(3 * K):
        for v in range(3 * (u // 3 + 1), 3 * K):
            W[u][v] = W[v][u] = next(it)
    assert next(it, None) is None and len(data) == 9 * K * (K - 1) // 2
    return W


def tables():
    # Suffix maxima cover arbitrary extra triples after the weighted range.
    A = [[[[0] * K for _ in range(K)] for _ in range(K)] for _ in range(3)]
    H = [[0] * B for _ in range(3)]
    for b in range((D + 1) // 2):
        coeff = [comb(b, j) * 2**j for j in range(b + 1)]
        for a in range(D - 2 * b):
            den = 3 ** (a + b)
            tails = [0]
            for q in reversed(coeff):
                tails.append(tails[-1] + q)
            assert tails[-1] == den
            for c in range(3):
                row = A[c][min(a, K - 1)][min(b, K - 1)]
                plain = H[c]
                for f in range((D - 1 - a - 2 * b - c) // 3 + 1):
                    d = a + 2 * b + 3 * f + c
                    length = max(0, a + b + f - d // 2)
                    w = (M * tails[length] + den - 1) // den
                    t = min(K - 1, f)
                    row[t] = max(row[t], w)
                    reach = min(B - 1, (2 * d - c) // 3, 2 * b + 4 * f + c)
                    plain[reach] = max(plain[reach], w)
            coeff = [2 * x + y for x, y in zip(coeff + [0], [0] + coeff)]
    for c in range(3):
        T = A[c]
        for a, b, f in product(range(K - 1, -1, -1), repeat=3):
            if a + 1 < K:
                T[a][b][f] = max(T[a][b][f], T[a + 1][b][f])
            if b + 1 < K:
                T[a][b][f] = max(T[a][b][f], T[a][b + 1][f])
            if f + 1 < K:
                T[a][b][f] = max(T[a][b][f], T[a][b][f + 1])
        for i in range(B - 2, -1, -1):
            H[c][i] = max(H[c][i], H[c][i + 1])
    return A, H


def side(row, i, surplus, earlier):
    # A sign +1 means the source wins. The walk must remain nonnegative.
    direction = 1 if earlier else -1
    targets = range(i - 1, -1, -1) if earlier else range(i + 1, K)
    positions = (2, 1, 0) if earlier else (0, 1, 2)
    states = {(0, 0, 0): 0}
    for t, j in enumerate(targets):
        options = []
        for signs in product((-1, 1), repeat=3):
            weight = sum(signs[r] * row[3 * j + r] for r in range(3))
            step = need = 0
            for r in positions:
                step += direction * signs[r]
                need = max(need, -step)
            k = signs.count(1)
            options.append((need, weight, k == 1, k == 2, k == 3))
        new = {}
        for (a, b, f), weight in states.items():
            start = surplus + direction * (2 * (a + 2 * b + 3 * f) - 3 * t)
            assert start >= 0
            for need, g, x, y, z in options:
                if start >= need:
                    key = (a + x, b + y, f + z)
                    if key not in new or new[key] < weight + g:
                        new[key] = weight + g
        assert new
        states = new
    return [(a, b, f, p) for (a, b, f), p in states.items()]


def check():
    W = read_weights()
    A, H = tables()

    def score(i, r, c):
        row = W[3 * i + r]
        left = side(row, i, 2 * c - 2 if r == 2 else r, True)
        right = side(row, i, 2 - 2 * c if r == 0 else 2 - r, False)
        T = A[c]
        return max(
            p + q + T[a + x][b + y][f + z] for a, b, f, p in left for x, y, z, q in right
        )

    block = []
    for i in range(K):
        middle = score(i, 1, 1)
        block.append(
            middle + max(score(i, 0, 0) + score(i, 2, 2), score(i, 0, 1) + score(i, 2, 1))
        )
    weighted = sum(block)
    plain = sum(max(H[0][i] + H[1][i] + H[2][i], 3 * H[1][i]) for i in range(K, B))
    assert Fraction(8, 9) ** 3 < Fraction(11, 12) ** 4
    err = 3 * B * Fraction(8, 9) ** (D // 2) + 36 * Fraction(11, 12) ** B
    print("Weighted blocks", *block)
    print("Weighted total", weighted, "/", M)
    print("Unweighted total", plain, "/", M)
    print("Tail below", 1 + int(10**7 * err), "/", 10**7)
    total = Fraction(weighted + plain, M) + err
    print("Overall below", 1 + int(10**7 * total), "/", 10**7)
    assert weighted == 1_879_491_029 and plain == 77_404_963
    assert total < Fraction(19_570_359, 10**7) < 2


if __name__ == "__main__":
    check()

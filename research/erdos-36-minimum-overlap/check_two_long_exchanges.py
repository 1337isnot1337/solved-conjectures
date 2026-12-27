"""Exact author checks of two-long-exchanges.md."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_cyclic_propagation import leading
from check_end_depths import moved_peak
from check_monotone_runs import data
from check_propagating_changes import endpoints, radius
from check_real_exchange_cutoff import corr, exchange, require, slope

BOTH = "1111100000000011110001100111"
ONE = "1111001101010000001101"
DEEP = "110011111100000000111001"


def admissible(a, K):
    h = a[::-1].index(0)
    if not a[0] or not h or a.index(0) <= h:
        return False
    for k in K:
        if k > 0 or (k - 1 not in K and k + 1 not in K):
            continue
        j = -k
        if a[j] or j + h >= len(a) or not a[-1 - j - h]:
            return False
        if k + 1 in K and a[-1 - j] < a[-j]:
            return False
    return True


def quad(a):
    return [x for x in a for _ in range(4)]


def fine_peaks(K):
    return sorted(
        [4 * k for k in K] + [4 * k + i for k in K if k + 1 in K for i in (1, 2, 3)]
    )


def columns(a, r):
    size = len(a)
    h = a[::-1].index(0)
    d = size - 1 - h
    coeffs = {2: {1: 3, d: 4}, 3: {d - 1: 1, d: -1}}
    for s in range(2, r + 1):
        terms = Counter([s, size - s])
        coeffs[6 * s - 4] = terms
    moves = {}
    for p, row in coeffs.items():
        b = [0] * size
        for s, t in row.items():
            for i, v in enumerate(exchange(a, s)):
                b[i] += t * v
        require(sum(b) == 0, "balance")
        moves[p] = b
    step = [0] * size
    step[d - 1] = 1
    step[1] = -1
    require(step == moves[3], "second transfer")
    return moves, coeffs


def check(a, K, stats, example=False):
    b = quad(a)
    F = fine_peaks(K)
    r = 1 + max(radius(k, F) for k in F)
    moves, coeffs = columns(b, r)
    changes = {}
    for k in F:
        v = slope(b, k, moves[2])
        row = (2, v) if v < 0 else leading(b, moves, k)
        require(row[1] < 0, ("leading", a, k, row))
        changes[k] = row
    stats["fine knots"] += len(F)
    stats["late products"] += sum(d > 5 and d % 6 == 5 for d, _ in changes.values())
    if not example:
        return
    _, m, J = data(b)
    require(m == 4 * data(a)[1] and J == F and endpoints(a, K), "peaks and coverage")
    top = max(d for d, v in changes.values())
    t = Fraction(1, 8)
    w = Counter()
    for d, row in coeffs.items():
        if d <= top:
            for s, x in row.items():
                w[s] += x * t**d
    den = 8**top
    v = [x * den for x in b]
    for s, x in w.items():
        y = x * den
        require(y >= 0 and y.denominator == 1, "weights")
        for i, z in enumerate(exchange(b, s)):
            v[i] += z * y.numerator
    for i, x in enumerate(b):
        require(
            v[i]
            == den * x
            + sum(8 ** (top - d) * u[i] for d, u in moves.items() if d <= top),
            "same ordinary profile",
        )
    new, at = moved_peak(v, den)
    require(new < Fraction(2 * m, len(b)) and all(k in F for k in at), "real peak")
    print(len(a), K, "last degree", top, "new ratio", new, "at", at)
    if a == list(map(int, BOTH)):
        require(
            K == [-9, -8, -7, -3, 3, 4, 5, 6, 7, 8, 9]
            and slope(a, 5, exchange(a, 1)) == 1,
            "both signs",
        )
        short = {d: u for d, u in moves.items() if d != 3}
        require(
            leading(b, short, 18) == (10, 2) and leading(b, moves, 18) == changes[18],
            "second transfer matters",
        )
        print("restored", changes[18])
    if a == list(map(int, ONE)):
        require(
            [k for k in K if slope(a, k, exchange(a, 1)) > 0] == [4, 8, 10],
            "three increases",
        )
    if a == list(map(int, DEEP)):
        require(changes[32] == (41, -1), "propagation")


def local_products():
    count = 0
    for n in range(3, 8):
        L = 2 * n
        for xs in combinations(range(2, L - 1), n - 3):
            a = [0] * L
            for j in [0, 1, L - 1, *xs]:
                a[j] = 1
            h = a[::-1].index(0)
            if a.index(0) <= h:
                continue
            for x in [a, a[::-1]]:
                b = [1 - v for v in x]
                U = [None] + [
                    [
                        i + j
                        for i, j in zip(exchange(x, p), exchange(x, L - p), strict=True)
                    ]
                    for p in range(1, n + 1)
                ]
                A = [corr(b, b, k) for k in range(L)]

                def delta(y, i, q):
                    return y[i - q] + y[i + q] - 2 * y[i]

                for s in range(2, n + 1):
                    for p in range(1, s):
                        q = s - p
                        for j in range(s, L - s):
                            z = (
                                2 * delta(A, j, q)
                                - delta(A, j + p, q)
                                - delta(A, j - p, q)
                            )
                            z += sum(
                                b[i] * delta(b, j - p + i, q)
                                - b[-1 - i] * delta(b, j + p - 1 - i, q)
                                for i in range(p)
                            )
                            z += sum(
                                b[i] * delta(x[::-1], j + q - 1 - i, p)
                                - b[-1 - i] * delta(x[::-1], j - q + i, p)
                                for i in range(q)
                            )
                            require(z == -corr(U[p], U[q], j), "cyclic product")
                            count += 1
    return count


def main():
    stats = Counter()
    for w in [BOTH, ONE, DEEP]:
        a = list(map(int, w))
        _, _, K = data(a)
        require(admissible(a, K), "example")
        check(a, K, Counter(), True)
    print("local products", local_products())
    for n in range(3, 10):
        for xs in combinations(range(2, 2 * n - 1), n - 3):
            a = [0] * (2 * n)
            for i in [0, 1, 2 * n - 1, *xs]:
                a[i] = 1
            if a.index(0) <= a[::-1].index(0):
                continue
            _, _, K = data(a)
            if not admissible(a, K):
                continue
            stats["words"] += 1
            stats["tied"] += int(any(k + 1 in K for k in K))
            stats["negative ties"] += int(any(k < 0 and k + 1 in K for k in K))
            stats["both tied"] += int(
                all(any(k * s > 0 and k + 1 in K for k in K) for s in [-1, 1])
            )
            stats["upward unit"] += int(any(slope(a, k, exchange(a, 1)) > 0 for k in K))
            stats["covered with ties"] += int(
                endpoints(a, K) and any(k + 1 in K for k in K)
            )
            check(a, K, stats)
    print(dict(stats))


if __name__ == "__main__":
    main()

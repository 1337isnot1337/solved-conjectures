"""Exact checks for forward-exchanges.md. Run with python3 -I -O -B."""

import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_adjacent_contacts import dot, midpoint_row, odd_column
from check_cell_transfers import columns, expansions
from check_end_depths import data, endpoint_counts
from check_real_exchange_cutoff import corr, exchange, require, slope


def check_identity():
    total = 0
    for n in range(1, 7):
        length = 2 * n
        for red in combinations(range(length), n):
            a = [int(i in red) for i in range(length)]
            b = [1 - x for x in a]
            values = [corr(a, b, k) for k in range(1 - 2 * length, 2 * length)]
            base = 2 * length - 1
            for s in range(1, length):
                f = [a[i + s] - a[i] for i in range(length - s)] + [0] * s
                v = exchange(a, s)
                o = odd_column(a, s)
                # Both exterior pieces of each zero-extended difference.
                x = a[:s] + [0] * (length - s) + [-t for t in a[-s:]]
                y = b[:s] + [0] * (length - s) + [-t for t in b[-s:]]
                for k in range(1 - length, length):
                    t = corr(f, f, k)
                    require(4 * t == corr(v, v, k) + corr(o, o, k), "orientations")
                    d = (
                        2 * values[base + k]
                        - values[base + k - s]
                        - values[base + k + s]
                    )
                    extra = corr(x, y, k)
                    require(t - slope(a, k, v) == d - extra, "exterior formula")
                    require(abs(k) < s or extra <= 0, "exterior sign")
                    total += 1
    return total


A = list(map(int, "111001000010100111"))
L = len(A)
D = [0, -152, -121, 72, 72, -72, 72, 158, 72, 119, -146, 97, -151, 72, 72, -92, -72, 0]
U = [-2 * x - y for x, y in zip(odd_column(A, 1), odd_column(A, 2), strict=True)]
C = [3 * x + y for x, y in zip(exchange(A, 1), exchange(A, 2), strict=True)]


def check_word():
    _, _, m, plus, minus = data(A)
    contacts = sorted(plus + [-j for j in minus])
    sigma = [1 - 2 * x for x in A]
    require(m == 4 and endpoint_counts(A, contacts) == (9, 9), "coverage")
    require(contacts == [-9, -8, -6, -4, -3, -2, -1, 1, 2, 3, 4, 6], "knots")
    require(expansions(columns(A), [D])[0] == 13, "native rank")
    require(
        expansions([odd_column(A, j) for j in range(1, L)], [U])[0] == 13, "odd rank"
    )
    require(D[0] == D[-1] == 0 and sum(D) == 0, "balance")
    require(all(sigma[i] * D[i] >= 72 for i in range(1, L - 1)), "inward")
    require(
        [slope(A, k, D) for k in contacts]
        == [-465, -446, -340, 0, 0, 0, -12, -12, -80, -109, -109, -370],
        "weak",
    )
    require([dot(midpoint_row(A, k), U) for k in [-4, -3]] == [-2, -9], "intervals")
    require(corr(D, D, 3) == -11161 and slope(A, -3, C) == 1, "failure")
    for k, target in [(-4, 6), (-3, 2), (-2, 4)]:
        z = 0
        for s, w in [(1, 3), (2, 1)]:
            f = [A[i + s] - A[i] if i + s < L else 0 for i in range(L)]
            z += w * corr(f, f, k)
        require(z - slope(A, k, C) == target, "joint repair")


def left_pieces(eta, delta, eps):
    # On each piece return the even and odd parts of the change.
    # The actual vector on the left is even minus odd.
    v1, v2 = exchange(A, 1), exchange(A, 2)
    o1, o2 = odd_column(A, 1), odd_column(A, 2)
    m = 1 - 4 * delta
    pairs = [
        (F(1, 4), D, U),
        (
            F(1, 4) + 3 * delta / 4,
            [eta * x / (2 * delta) for x in v1],
            [eta * x / (2 * delta) for x in o1],
        ),
        (
            F(1, 4) + delta,
            [eta * x / (2 * delta) for x in v2],
            [eta * x / (2 * delta) for x in o2],
        ),
        (
            F(1, 2),
            [(D[i] - eta * C[i] / 2) / m for i in range(L)],
            [(U[i] - eta * (3 * o1[i] + o2[i]) / 2) / m for i in range(L)],
        ),
    ]
    for cut, e, o in pairs:
        yield (
            cut,
            [
                eps * v + eps**2 * eta**2 * c / (2 * delta)
                for v, c in zip(e, C, strict=True)
            ],
            [eps * x for x in o],
        )


def weights(pieces, t):
    # Build the signed mask expansion first. Then subtract it from
    # a uniform reserve to realize the complement.
    even = expansions(columns(A), [e for h, e, o in pieces])[1]
    odd = expansions(
        [odd_column(A, j) for j in range(1, L)], [o for h, e, o in pieces]
    )[1]
    coeff = defaultdict(F)
    for i, (end, e, o) in enumerate(pieces):
        for j in range(1, L):
            p = even[i][j - 1] - (even[i + 1][j - 1] if i + 1 < len(pieces) else 0)
            q = odd[i][j - 1] - (odd[i + 1][j - 1] if i + 1 < len(pieces) else 0)
            for r in range(j):
                coeff[r + t * end] += p + q
                coeff[r] -= p + q
                coeff[r + 1 - t * end] += q - p
                coeff[r + 1] += p - q
    result = {s: -v for s, v in coeff.items()}
    remaining = F(2, L)
    phases = {s % 1 for s in coeff} | {F(0)}
    for h in phases:
        reserve = max([F(0)] + [v for s, v in coeff.items() if s % 1 == h])
        remaining -= reserve
        for j in range(L):
            result[j + h] = result.get(j + h, 0) + reserve
    require(remaining > 0, "reserve")
    for j in range(L):
        result[j] += remaining
    require(min(result.values()) >= 0, "nonnegative")
    return {s: v for s, v in result.items() if v and 0 < s < L}


def sweep(pieces, t):
    coeff = weights(pieces, t)
    cuts = sorted(
        {
            i + s
            for i in range(L + 1)
            for d in coeff
            for s in (0, d, -d)
            if 0 <= i + s <= L
        }
    )
    red, blue = {}, {}
    r = b = mass = size = 0
    for lo, hi in pairwise(cuts):
        i = int(lo)
        x = A[i] + sum(
            w * (A[int(pos)] - A[i])
            for s, w in coeff.items()
            for pos in (lo + s, lo - s)
            if 0 <= pos < L
        )
        phase = (lo + hi) / 2 - i
        expected = 1 - A[i]
        for cut, e, o in pieces:
            if min(phase, 1 - phase) < t * cut:
                expected -= e[i] + (-1 if phase < F(1, 2) else 1) * o[i]
                break
        require(0 <= x <= 1 and x == expected, "height")
        mass += (hi - lo) * x
        size += (hi - lo) * abs(x - (1 - A[i]))
        red[lo], blue[lo] = x - r, 1 - x - b
        r, b = x, 1 - x
    red[L], blue[L] = -r, -b
    require(mass == L // 2 and size > 0, "balance")
    # Slopes change by minus the correlation of the two jump measures.
    jumps = defaultdict(F)
    for i, x in red.items():
        for j, y in blue.items():
            jumps[j - i] -= x * y
    value = delta = best = 0
    pos = -L
    for lag, step in sorted(jumps.items()):
        value += (lag - pos) * delta
        if value > best:
            best, where = value, lag
        delta += step
        pos = lag
    require(value == delta == 0, "sweep")
    require(best < 4, "improvement")
    return where, (4 - best) / t, size / t, len(coeff)


if __name__ == "__main__":
    check_word()
    pieces = list(left_pieces(F(1, 8), F(1, 2**24), F(1, 2**46)))
    base = sweep(pieces, F(1, 2))
    other = sweep(pieces, F(1, 6))
    require(base == other, "path")
    require(base[0] == 3 and base[3] == 120, "peak and support")
    require(base[1] > F(1, 2**75) and base[1] * 2**39 > base[2], "rate")
    print("Peak lag, scaled drop, scaled size, distances:", *base)
    print("Forward identities:", check_identity())

"""Exact finite checks for surviving-magnitudes.md. Standard library only."""

import sys
from itertools import permutations, product
from math import gcd, lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))


def require(condition, label):
    if not condition:
        raise ValueError(label)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def difference(x, y):
    return tuple(a - b for a, b in zip(x, y))


def extend(basis, rows):
    basis = list(basis)
    for row in rows:
        x = list(row)
        for i, y in basis:
            if x[i]:
                x = [s * y[i] - x[i] * t for s, t in zip(x, y)]
        j = next((k for k, t in enumerate(x) if t), None)
        if j is not None:
            basis.append((j, x))
    return basis


def patterns():
    for h in product((-1, 0, 1), repeat=4):
        zeros = h.count(0)
        for signs in product((-1, 1), repeat=zeros):
            # Simultaneously negating u and swapping the two sides of each
            # band preserves the tests. Keep the positive first nonzero sign.
            if signs and signs[0] < 0:
                continue
            it = iter(signs)
            u = tuple(0 if t else next(it) for t in h)
            yield h, u


def candidates(total, numerator):
    # Generate sorted positive primitive weights. For each possible h, two
    # dot products fix the constraints on the last two weights.
    lookup = {}
    for h, u in patterns():
        a, b, c, d = h
        lookup.setdefault((a, b), {}).setdefault((c, d), []).append(u)
    for i in range(1, total // 4 + 1):
        for j in range(i, (total - i) // 3 + 1):
            left = total - i - j
            needed = {}
            for (a, b), pairs in lookup.items():
                target = numerator - i * a - j * b
                for (c, d), us in pairs.items():
                    if c == d:
                        if target != c * left:
                            continue
                        for k in range(j, left // 2 + 1):
                            needed.setdefault(k, []).extend(us)
                    else:
                        k, r = divmod(target - d * left, c - d)
                        if not r and j <= k <= left // 2:
                            needed.setdefault(k, []).extend(us)
            for k, us in needed.items():
                if gcd(i, j, k, total) != 1:
                    continue
                w = (i, j, k, left - k)
                for u in us:
                    yield w, u


def box_rows(w, target):
    # Meet two pairs of terms to enumerate x in [-2,2]^4 with x.w=target.
    i, j, k, l = w
    left = {}
    for a in range(-2, 3):
        for b in range(-2, 3):
            left.setdefault(i * a + j * b, []).append((a, b))
    for c in range(-2, 3):
        for d in range(-2, 3):
            for a, b in left.get(target - k * c - l * d, ()):
                yield a, b, c, d


def band_spaces(w, u, inside):
    # A left row x and a right row y have x.w+y.w=u.w.
    # Within one band all left rows have a common value x.w.
    ranges = [range(-1, 2) if k in inside else range(-1, 1) for k in range(4)]
    left = {}
    right = {}
    for x in product(*ranges):
        left.setdefault(dot(w, x), []).append(x)
        y = tuple(-t for t in x)
        right.setdefault(dot(w, y), []).append(y)
    for value, rows in left.items():
        partners = right.get(dot(u, w) - value, [])
        if partners:
            yield [
                tuple(a + b - t for a, b, t in zip(x, y, u))
                for x in rows
                for y in partners
            ]


def compatible(w, u):
    require(dot(u, w) % 2 == 1, "central row must be impossible")
    for order in permutations(range(4)):
        # The sets of inside coordinates are nested. Missing bands, also
        # those from equal cutoffs, impose no equations.
        states = [[]]
        for r in range(4):
            new = []
            for rows in band_spaces(w, u, order[:r]):
                for basis in states:
                    more = extend(basis, rows)
                    if len(more) >= 3:
                        return True
                    if len(more) > len(basis):
                        new.append(more)
            states.extend(new)
    return False


def arithmetic():
    totals = [0] * 4
    for d in range(1, 321):
        for b in range(5 * d // 21 + 1, (16 * d - 1) // 67 + 1):
            totals[0] += 1
            for w, u in candidates(d, b):
                totals[1] += 1
                t = dot(u, w)
                rows = list(box_rows(w, t))
                if len(extend([], (difference(x, u) for x in rows))) < 3:
                    continue
                totals[2] += 1
                # For odd t a central row 2H cannot occur, so at least
                # one coordinate must be exterior in every selected row.
                if t % 2 and all(
                    len(extend([], (difference(x, u) for x in rows if abs(x[k]) <= 1)))
                    < 3
                    for k in range(4)
                ):
                    continue
                totals[3] += 1
                print("last filter", w, u)
                require(not compatible(w, u), "possible rank three")
    print("arithmetic totals", totals)

    require(totals == [27, 865723, 64, 7], "expected filter counts")


def replay(word, num, den, first, second, rank):
    from check_monotone_runs import data
    from check_propagating_changes import endpoints, solve
    from check_real_exchange_cutoff import corr, exchange, slope
    from check_reverse_dilation import polynomial

    a = list(map(int, word))
    size = len(a)
    n = size // 2
    counts, m, peaks = data(a)
    peaks = set(peaks)
    require(
        sum(a) == n and (n - 2 * m) * den == n * num and endpoints(a, peaks),
        "ratio or endpoints",
    )
    require(a[:6] == [1] * 5 + [0] and a[-2:] == [1, 0], "end lengths")
    require(all(k + 1 not in peaks or {-k, -k - 1} <= peaks for k in peaks), "paired")
    _, free, live = polynomial(a, 1, peaks)
    live.sort()
    jset = sorted(k for k in live if k > 0)
    require(live == [-k for k in reversed(jset)] + jset, "both signs")
    require(all(i in free for i in first + second), "support")

    def pair(sites):
        u = [sites.count(i) for i in range(size)]
        require(all(slope(a, j, u) == slope(a, -j, u) for j in jset), "sign symmetry")
        return u

    direct = difference(pair(first), pair(second))
    require(all(slope(a, k, direct) == -1 for k in live), "strict paired slopes")

    def observe(x):
        return [x[i] for i in range(size) if i not in free] + [
            slope(a, k, x) for k in live
        ]

    cols = [exchange(a, s) for s in range(1, size)]
    projected = [observe(x) for x in cols]
    target = observe(direct)
    weights, pivots = solve(projected, target)
    basis = [[0] * (size - len(free)) + [int(abs(k) == j) for k in live] for j in jset]
    _, more = solve(projected + basis, [0] * len(target))
    require(len(pivots) == rank == len(more), "all equal slope vectors")
    # Clear all denominators. The implemented move is the complement of
    # a + t^3 V_1 + t^7 z, where z has the observed values of direct.
    h = lcm(*(x.denominator for x in weights))
    z = [int(h * x) for x in weights]
    for b in range(1, 60):
        r = 2**b
        raw = z.copy()
        raw[0] += h * r**4
        total = n * h * r**7
        ordinary = [h * r**7 - n * x for x in raw]
        if min(ordinary) < 0:
            continue
        f = [x * total + dot(row, ordinary) for x, row in zip(a, zip(*cols))]
        if min(f) < 0 or max(f) > total:
            continue
        require(sum(f) == n * total, "mass")
        other = [total - y for y in f]
        if max(corr(f, other, k) for k in counts) < m * total**2:
            print(
                "cells",
                size,
                "peak",
                m,
                "remaining",
                jset,
                "rank",
                rank,
                "reciprocal",
                r,
            )
            return
    raise ValueError("rational replay")


def examples():
    replay(
        "1111101110001100101111101011010000001000000000000101011101100100101011000111111110",
        5,
        41,
        (4, 73),
        (49, 49),
        38,
    )
    replay(
        "1111101111101000110000110001110101111101000000100000001000000101001000001100000110110010010111101111011101010001011111111110",
        3,
        31,
        (4, 111),
        (4, 122),
        52,
    )
    replay(
        "111110001111011000111011111111011000000000110010111101011000010000000000100010001001000001101011101000001011111110111100111110",
        5,
        63,
        (4, 117),
        (17, 56),
        57,
    )


if __name__ == "__main__":
    examples()
    arithmetic()

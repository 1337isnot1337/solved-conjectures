"""Exact checks of mirror disagreement paths for Erdős #36."""

import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_adjacent_contacts import dot, midpoint_row, odd_column
from check_cell_transfers import columns, expansions, gradients, slopes
from check_end_depths import data, endpoint_counts
from check_plateau_exchanges import require

A = list(map(int, "10100000101111110110011000"))
DA = [
    -1,
    38,
    -1,
    1,
    1,
    1,
    1,
    1,
    -18,
    1,
    -6,
    -1,
    -1,
    -46,
    -1,
    -9,
    2,
    -1,
    -1,
    1,
    1,
    -88,
    -1,
    79,
    9,
    39,
]
B = list(map(int, "010010001111111010101100001100"))
DB = [
    1,
    -75,
    75,
    76,
    -43,
    52,
    74,
    1,
    -1,
    -76,
    -76,
    -4,
    -56,
    -1,
    -1,
    46,
    -76,
    57,
    -36,
    8,
    -2,
    -2,
    15,
    1,
    53,
    1,
    -12,
    -76,
    76,
    1,
]


def auto(x, k):
    r = abs(k)
    return dot(x[:len(x) - r], x[r:]) if r < len(x) else 0


def l1(x):
    return sum(map(abs, x))


def graph(a):
    n = len(a) // 2
    end = len(a) - 1
    _, _, m, plus, minus = data(a)
    contacts = sorted([-q for q in minus] + plus)
    starts = [k for k in contacts if k + 1 in contacts]
    v = [x - y for x, y in zip(a, a[::-1], strict=True)]
    vertices = {i for i, t in enumerate(v) if t}
    marked = set()
    lists = {}
    rows = [midpoint_row(a, k) for k in starts]
    odd = [odd_column(a, j) for j in range(1, len(a))]
    total = [sum(col) for col in zip(*odd, strict=True)]
    checked = 0
    for k, h in zip(starts, rows, strict=True):
        j, sign = (k, 1) if k > 0 else (-k - 1, -1)
        if sign * v[j] == 1:
            marked.add(j)
        pairs = []
        for i in sorted(vertices):
            for offset in (0, 1):
                l = i + j + offset
                if l not in vertices:
                    continue
                pairs.append((i, l) if v[i] * v[l] * (-1) ** offset == 1 else (l, i))
        lists[k] = pairs
        require(
            sorted(pairs) == sorted((end - y, end - x) for x, y in pairs), "reflection"
        )
        require(dot(h, total) == 2 * m - n + n * sign * v[j], "incidence")
        # Coefficients of (5) on the antisymmetric basis, including the
        # sign in the divergence equation.  Keep repeated arcs.
        diff = [0] * len(a)
        for x, y in pairs:
            diff[x] += 1
            diff[y] -= 1
        diff[j] -= sign * v[j]
        diff[end - j] += sign * v[j]
        for i in sorted(vertices):
            if i < n:
                require(diff[i] == v[i] * (h[i] + h[end - i]), "mirror row")
                checked += 1
    reachable = marked.copy()
    while True:
        nxt = reachable | {
            y for pairs in lists.values() for x, y in pairs if x in reachable
        }
        if nxt == reachable:
            break
        reachable = nxt
    reflected = {end - i for i in reachable}

    def labels(pos):
        return [t * ((i in pos) - ((end - i) in pos)) for i, t in enumerate(v)]

    def combine(g):
        return [p + n * t for p, t in zip(total, g, strict=True)]

    if not reachable & reflected:
        require(
            all(dot(row, combine(labels(reachable))) <= 2 * m - n for row in rows),
            "path test",
        )
    q = max([0] + [i + 1 for i in vertices if i < n])
    if all(max(k + 1, -k) <= len(a) - 2 * q for k in starts):
        require(
            all(dot(row, combine(labels(range(n)))) == 2 * m - n for row in rows),
            "symmetric middle",
        )
    return checked, contacts, starts, marked, reachable, labels, combine, odd, rows, m


def fixed_profile(d, contacts, u, rows, even_coef, odd_coef):
    size = 4096
    mag = list(map(abs, d))
    require(all(abs(y) <= 10 * abs(z) for z, y in zip(d, u, strict=True)), "inward")
    require(2 * max(mag) == 176, "height cap")
    require(auto(d, 2) == -3368, "constant change raises lag 2")
    products = [200 * auto(d, k) + 100 * auto(mag, k) + auto(u, k) for k in contacts]
    require(min(products) == 24427, "quadratic margin")
    require(max(abs(dot(h, mag)) for h in rows) == 102, "period bound")
    for h in rows:
        acc = 0
        for i in range(size // 2):
            acc += dot(h, u) if i < size // 4 else 10 * (-1) ** i * dot(h, mag)
            require(acc <= -1, "strict slope at fine contacts")
    t = F(1, 2**60)
    require(t * 176 < 1 and t * 26 * 176**2 < F(1, 40960), "active fine knots")
    require(t * (26 * 176 + t * 26 * 176**2) < F(1, size), "inactive fine knots")
    cost = l1(even_coef) + 8 * 25 * (l1(odd_coef[0]) / 10 + 1024 * l1(odd_coef[1]))
    require(t * cost < F(1, 13 * size), "nonnegative reserve")
    print("Scaled coefficient bound", t * cost)


def example(a, d):
    _, contacts, starts, marked, reach, labels, combine, odd, rows, m = graph(a)
    n = len(a) // 2
    require(endpoint_counts(a, contacts) == (n, n), "full endpoint coverage")
    sig = [1 - 2 * x for x in a]
    require(
        all(x * y > 0 for x, y in zip(d, sig, strict=True)) and sum(d) == 0,
        "inward mean",
    )
    grads = gradients(a, contacts)
    require(not any(slopes(grads, d)), "all integer slopes zero")
    rank, (coef,) = expansions(columns(a), [d])
    first = labels(range(n))
    if a == A:
        require(
            m == 6
            and rank == 25
            and contacts == [-9, -8, -7, -6, -5, 1, 2, 3, 5, 6, 7],
            "26 contacts",
        )
        require(marked == {2, 7} and len(starts) == 8, "26 marks")
        require(max(i + 1 for i, x in enumerate(first[:n]) if x) == 8, "end width")
        require(
            slopes(rows, combine([0] * 26)) == [-1, 12, -1, -1, -1, 12, -1, -1],
            "incidence only",
        )
        u = combine(first)
        require(slopes(rows, u) == [-1] * 8, "26 odd margins")
        ro, exp = expansions(odd, [u, list(map(abs, d))])
        require(ro == 25, "26 odd rank")
        fixed_profile(d, contacts, u, rows, coef, exp)
    else:
        require(
            m == 7 and rank == 27 and contacts == [-4, -3, -1, 1, 2, 3, 11],
            "30 contacts",
        )
        require(marked == {1, 3} and reach == {1, 2, 3, 4}, "30 reachability")
        require(slopes(rows, combine(first)) == [-31, -16, 29], "all first-half labels")
        g = labels(reach)
        require(expansions(odd, [g])[0] == 27, "30 odd span")
        require(slopes(rows, combine(g)) == [-1, -1, -1], "30 odd margins")
        pulse = odd_column(a, 17)
        require(max(map(abs, pulse)) <= 1, "inward pulse")
        gains = [
            auto(sig, k) + auto(pulse, k) - dot(row, sig)
            for k, row in zip(contacts, grads, strict=True)
        ]
        require(gains == [3, 2, 2, 2, 1, 2, 1], "uniform correction")
    print("Checked example on", len(a), "cells")


def small():
    checked = 0
    count = 0
    for n in range(1, 8):
        for red in combinations(range(2 * n), n):
            a = [int(i in red) for i in range(2 * n)]
            checked += graph(a)[0]
            count += 1
    print("Balanced words", count, "mirror basis checks", checked)


if __name__ == "__main__":
    example(A, DA)
    example(B, DB)
    small()

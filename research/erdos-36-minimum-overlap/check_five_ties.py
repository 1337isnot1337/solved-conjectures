"""Exact finite exclusion, identity tests and distance replays for five-ties.md."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, pairwise, product
from math import gcd, lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_adjacent_contacts import dot, midpoint_row
from check_cell_transfers import (
    check_implementation,
    columns,
    eliminate,
    expansions,
    gradients,
    slopes,
)
from check_end_depths import data, endpoint_counts, moved_peak
from check_plateau_exchanges import require


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum(
        (-1) ** j * x * determinant([r[:j] + r[j + 1 :] for r in matrix[1:]])
        for j, x in enumerate(matrix[0])
        if x
    )


def cofactors(matrix):
    return [
        tuple(
            (-1) ** (i + j)
            * determinant([r[:j] + r[j + 1 :] for h, r in enumerate(matrix) if h != i])
            for j in range(len(matrix))
        )
        for i in range(len(matrix))
    ]


def rank(rows):
    basis = []
    for u in rows:
        for j, w in basis:
            if u[j]:
                u = [w[j] * a - u[j] * b for a, b in zip(u, w)]
        if any(u):
            basis.append((next(j for j, t in enumerate(u) if t), u))
    return len(basis)


def parameters():
    """d is the weight sum, g/d the ratio, r = t times the board length."""
    for d in range(1, 2237):
        for g in range(51 * d // 134 + 1, (8 * d + 20) // 21):
            q = d // gcd(g, d)
            require(q >= 155, "ratio denominator")
            for r in range(2 * q, 2 * g + 1, 2 * q):
                for t in range(1, 1 + r // (2 * q)):
                    if r % (2 * t * q) == 0:
                        yield d, g, r, t


def basis_matrix(rows):
    for i in range(5):
        last = tuple(int(i == j) for j in range(5))
        c = cofactors(rows + [last])
        if c[-1][i]:
            return c, c[-1][i]
    raise ValueError("rank four expected")


def candidates(rows, params):
    # N = transpose(c) @ (d,g,g,r,w) / den, with w one of the weights.
    c, den = basis_matrix(rows)
    base = set()
    for y in product((-1, 0, 1), repeat=5):
        a, b, f, h, j = (dot(y, row) for row in c)
        base.add((a, b + f, h, j))
    for d, g, r, t in params:
        raw = tuple(a * d + (b + f) * g + h * r for a, b, f, h, j in zip(*c))
        if any(z * den <= 0 for z, w in zip(raw, c[-1]) if not w):
            continue
        possible = set()
        for a, b, h, j in base:
            rhs = t * den - a * d - b * g - h * r
            if j:
                if rhs % j == 0 and 1 <= rhs // j < d:
                    possible.add(rhs // j)
            elif not rhs:
                # This endpoint equation gives no further constraint.
                possible.update(range(1, d))
                break
        for w in possible:
            scaled = tuple(a + w * b for a, b in zip(raw, c[-1]))
            if any(x % den or x * den <= 0 for x in scaled):
                continue
            weights = tuple(x // den for x in scaled)
            if gcd(*weights) == 1:
                require(slopes(rows, weights) == [d, g, g, r], "reconstructed weights")
                yield tuple(sorted(weights)), t


def allowed_rank(weights, t):
    # Match the first three terms with the last two to recover every row.
    a, b, c, e, f = weights
    pairs = {}
    for i, j in product(range(-2, 3), repeat=2):
        pairs.setdefault(e * i + f * j, []).append((i, j))
    return rank(
        (i, j, k, u, w)
        for i, j, k in product(range(-2, 3), repeat=3)
        for u, w in pairs.get(t - a * i - b * j - c * k, ())
    )


def exclude():
    params = list(parameters())
    # Zero charge, or on exactly one sign a charge one with either spin,
    # or a charge two with spin zero.
    labels = [
        (0, 0, 0),
        (1, 0, -1),
        (1, 0, 1),
        (2, 0, 0),
        (0, 1, -1),
        (0, 1, 1),
        (0, 2, 0),
    ]
    tested = set()
    patterns = 0
    for pattern in combinations_with_replacement(labels, 5):
        if labels[0] not in pattern:
            continue
        p, q, v = zip(*pattern)
        if not any(p) or not any(q):
            continue
        rows = [(1,) * 5, p, q, v]
        if rank(rows) < 4:
            continue
        patterns += 1
        if 1 in v:
            tested.update(candidates(rows, params))
    counts = Counter(allowed_rank(w, t) for w, t in tested)
    require(
        len(params) == 311 and patterns == 87 and len(tested) == 59084,
        "enumeration totals",
    )
    require(counts == {1: 339, 2: 28265, 3: 20925, 4: 9555}, "no full-rank family")
    print(
        len(params),
        "parameters,",
        patterns,
        "label lists,",
        len(tested),
        "weight tests",
        sorted(counts.items()),
    )


def identities():
    knots = edges = 0
    for n in range(1, 7):
        length = 2 * n
        e = length - 1
        for bits in combinations(range(length), n):
            a = [int(i in bits) for i in range(length)]
            b = [1 - x for x in a]
            sig = [1 - 2 * x for x in a]
            _, _, m, pos, neg = data(a)
            contacts = set(pos + [-j for j in neg])
            z = [
                (i + 1) * (a[min(e, i + 1)] - x) + (length - i) * (a[max(0, i - 1)] - x)
                for i, x in enumerate(a)
            ]
            require(sum(z) == length * (a[0] + a[e] - 1), "jump mass")
            for k in contacts:
                if k - 1 in contacts and k + 1 in contacts:
                    j = abs(k)
                    h = (
                        a[0] * b[j] + b[e] * a[e - j]
                        if k > 0
                        else a[e] * b[e - j] + b[0] * a[j]
                    )
                    require(
                        dot(gradients(a, [k])[0], z) == length * h - 2 * m,
                        "jump evaluation",
                    )
                    knots += 1
                if k + 1 not in contacts:
                    continue
                j = max(k, -k - 1)
                hp, hm = (b[j] + a[e - j], 0) if k > 0 else (0, a[j] + b[e - j])
                hrow = midpoint_row(a, k)
                values = [
                    (b[i + k] if 0 <= i + k < length else 0)
                    - (a[i - k - 1] if 0 <= i - k - 1 < length else 0)
                    for i in range(length + 1)
                ]
                require(
                    hrow == [y - x for x, y in pairwise(values)],
                    "vertex differences",
                )
                require(sum(hrow) == hm - hp and abs(hrow[0]) <= 1, "edge endpoints")
                require(abs(dot(sig, hrow)) == (hp + hm == 1), "spin identity")
                edges += 1
    print(knots, "interior knots,", edges, "edges through twelve cells")


def implement(w):
    a = list(map(int, w))
    n = len(a) // 2
    L = 2 * n
    _, _, m, P, N = data(a)
    K = sorted(P + [-j for j in N])
    require(endpoint_counts(a, K) == (n, n), "endpoint coverage")
    V = columns(a)
    v = V[0]
    H = gradients(a, K)
    require(all(max(slopes(H, y)) >= 0 for y in V), "no single strict distance")
    B = slopes(H, v)
    Z = [k for k, b in zip(K, B) if not b]
    require(
        max(B) == 0 and len(Z) == 3 and all(k - 1 in K and k + 1 in K for k in Z),
        "residual knots",
    )
    G = gradients(a, Z)
    # Prescribe zero off the jump cells and -1 at the three knots.
    M = [[c for c, e in zip(u, v) if not e] + slopes(G, u) for u in V]
    rank, [c] = expansions(M, [[0] * v.count(0) + [-1] * 3])
    r0 = len(eliminate([r for r, x in zip(zip(*V), v) if not x], L - 1)[1])
    require(rank == r0 + 3, "arbitrary slopes")
    x = [dot(c, row) for row in zip(*V)]
    require(
        slopes(G, x) == [-1] * 3 and all(not y or f for y, f in zip(x, v)), "correction"
    )
    scale = 1
    while True:
        z = [scale * r + y for r, y in zip(v, x)]
        if all((1 - 2 * b) * y >= 0 for b, y in zip(a, z)) and max(slopes(H, z)) < 0:
            break
        scale *= 2
    c[0] += scale
    t = 1
    while (
        t < n * max(c)
        or t < max(map(abs, z))
        or t <= sum(y * y for y in z) / min(1, -max(slopes(H, z)))
        or t <= 2 * sum(map(abs, z))
    ):
        t *= 2
    mul = lcm(*(y.denominator for y in z))
    t0 = t
    t *= mul
    z = [int(y * mul) for y in z]
    c = [mul * y for y in c]
    peak, knots = moved_peak([t * b + y for b, y in zip(a, z)], t)
    require(peak < Fraction(m, n), "strict peak drop")
    check_implementation(a, z, c, t, peak, knots)
    srank = len(eliminate(V, L)[1])
    print(w, K, Z, srank, r0, scale, t0, peak, knots)


if __name__ == "__main__":
    identities()
    for w in [
        "1011011100000001101101",
        "10001000111011111101100000",
        "10110001110111010000001101",
    ]:
        implement(w)
    exclude()

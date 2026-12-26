"""Exact checks of affine exchange paths and the middle-half criterion."""

import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_adjacent_contacts import odd_column
from check_cell_transfers import columns, expansions
from check_real_exchange_cutoff import corr, exchange, require, slope
from check_successive_moves import A, K, R, T, verify_rounds


def repeat(x, q):
    return [t for t in x for _ in range(q)]


def norm(x):
    return sum(map(abs, x))


def overlap(f, unit, k):
    return corr(f, [unit - x for x in f], k)


def apply(f, weights):
    return [
        sum(w * x for w, x in zip(weights.values(), row, strict=True))
        for row in zip(*(exchange(f, j) for j in weights), strict=True)
    ]


def check_path():
    h = 8192
    unit = h**3
    d = verify_rounds()
    w = [[v] * 3 for v in d]
    for i, row in zip(T, [[-1, -2, 0], [1, 2, 0], [0, 0, -3], [2, 0, 1]], strict=True):
        w[i] = [d[i] + h * h * r for r in row]
    middle = [row[1] for row in w]
    diff = [F(x + z, 2) - y for x, y, z in w]
    odd = [F(z - x, 2) for x, y, z in w]
    _, (e1, e2) = expansions(columns(A), [middle, diff])
    _, (o1,) = expansions([odd_column(A, j) for j in range(1, len(A))], [odd])

    # Signed expansion for the perturbation of A, in units h^(-3).
    co = defaultdict(F)
    for width, even, od in [(3, e1, [0] * len(o1)), (2, e2, o1)]:
        for j, (s, o) in enumerate(zip(even, od, strict=True), 1):
            for i in range(j):
                co[12 * i] += -s - o
                co[12 * i + width] += s + o
                co[12 * (i + 1)] += s - o
                co[12 * (i + 1) - width] += -s + o
    base = repeat(A, 12)
    goal = [v for x, y, z in w for v in (x, x, y, 0, 0, 0, 0, 0, 0, y, z, z)]
    require(apply(base, co) == goal, "signed formula")
    require(all(not any(w[i]) for i in range(len(A)) if i not in R), "support")
    require(sum(goal) == 0 and norm(goal) == 6 * (4 * h * h + 36), "exact size")
    n = len(A) // 2
    budget = [max(F(0), *(co[i] for i in range(j, len(base), 12))) for j in range(12)]
    require(n * sum(budget) < F(2, 5) * unit, "reserve")
    budget[0] += F(unit, n) - sum(budget)
    weights = {i: budget[i % 12] - co[i] for i in range(len(base))}
    require(min(weights.values()) >= 0, "ordinary weights")
    change = apply(base, weights)
    require(
        change == [unit * (1 - 2 * c) - v for c, v in zip(base, goal, strict=True)],
        "complement",
    )
    f = [unit * c + v for c, v in zip(base, goal, strict=True)]
    require(min(f) >= 0 and max(f) <= unit, "box")
    vals = {k: overlap(f, unit, k) for k in range(-len(f), len(f) + 1)}
    best = max(vals.values())
    require(8 * 12 * unit**2 - best == 6 * (h * h + 3), "peak drop")
    require([k for k, v in vals.items() if v == best] == [-120], "witness")
    # Any ordinary exchange supported in R would have to use one of
    # the integer columns supported there after taking cell means.
    require(
        all(
            not any(v) or any(x for i, x in enumerate(v) if i not in R)
            for v in columns(A)
        ),
        "original orientation",
    )
    require(-10 in K, "contact")
    positive = [i for i, weight in weights.items() if weight > 0]
    require(len(positive) == 166, "positive weight count")
    require([i for i in positive if not any(exchange(base, i))] == [0], "null columns")
    return len(positive)


def small_words():
    for n in range(1, 5):
        for red in combinations(range(2 * n), n):
            yield [int(i in red) for i in range(2 * n)]


def check_scaling():
    # Perturbations about the complement on the two outer quarters.
    # The two patterns have no assumed reflection symmetry. At t=1/2
    # each occupied phase has half its old width.
    checked = 0
    for a in small_words():
        b = [1 - i for i in a]
        sign = [2 * i - 1 for i in a]
        old = [
            4 * x + y * d for x, y in zip(b, sign, strict=True) for d in (1, 0, 0, 3)
        ]
        new = [
            4 * x + y * d
            for x, y in zip(b, sign, strict=True)
            for d in (1, 0, 0, 0, 0, 0, 0, 3)
        ]
        for k in range(-len(a), len(a) + 1):
            for h in range(-2, 3):
                require(
                    overlap(new, 4, 8 * k + h)
                    == 64 * overlap(b, 1, k) + overlap(old, 4, 4 * k + h),
                    "shrink identity",
                )
                checked += 1
    return checked


def check_projection():
    # Grid cuts are 0, 2, 5, 7, 10, 12. Interpolation of the two
    # enclosing distances must give precisely each piece mean.
    cuts = [0, 2, 5, 7, 10, 12]
    checked = 0
    for a in small_words():
        f = repeat(a, 12)
        for j in range(len(a)):
            for lo, hi in pairwise(cuts):
                x = exchange(f, 12 * j + lo)
                y = exchange(f, 12 * j + hi)
                for h in range(lo + 1, hi):
                    z = exchange(f, 12 * j + h)
                    v = [(hi - h) * r + (h - lo) * s for r, s in zip(x, y, strict=True)]
                    for i in range(0, len(f), 12):
                        for l, r in pairwise(cuts):
                            total = sum(z[i + l : i + r]) * (hi - lo)
                            require(
                                all(w * (r - l) == total for w in v[i + l : i + r]),
                                "mean",
                            )
                    checked += 1
    return checked


def phase_cut(r):
    # 32 psi(r/32) from the breakpoints of the prescribed cut map.
    if r <= 4 or r >= 28:
        return r
    if r <= 8:
        return 3 * r - 8
    if r <= 24:
        return 16
    return 3 * r - 56


def check_middle():
    # Strips of width one in 32 subcells, with independent central and
    # edge heights. Compare every perturbed prefix and kernel phase.
    checked = 0
    rate = [1] * 4 + [3] * 4 + [0] * 16 + [3] * 4 + [1] * 4
    for r in range(33):
        require(sum(rate[:r]) == phase_cut(r), "phase cut")
    for a in small_words():
        f = repeat(a, 32)
        x = [
            (2 * c - 1) * v
            for i, c in enumerate(a)
            for v in [1 + i] + [2 + i % 2] * 30 + [3 + i]
        ]
        y = [u * rate[i % 32] for i, u in enumerate(x)]
        require(norm(x) == norm(y), "mass")
        for i in range(0, len(x), 32):
            require(not any(y[i + 8 : i + 24]), "middle half")
            for r in range(33):
                require(
                    sum(y[i : i + r]) == sum(x[i : i + phase_cut(r)]),
                    "cell prefix",
                )
        for k in range(-2, 3):
            for r in range(33):
                require(
                    slope(f, 32 * k + r, y) == slope(f, 32 * k + phase_cut(r), x),
                    "kernel",
                )
                checked += 1
    return checked


if __name__ == "__main__":
    print("Positive weights including the null distance zero:", check_path())
    print("Shrink identities:", check_scaling())
    print("Distance projections:", check_projection())
    print("Redistributed kernel values:", check_middle())

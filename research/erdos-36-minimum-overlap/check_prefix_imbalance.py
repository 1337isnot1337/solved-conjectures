#!/usr/bin/env python3
"""Integer verification of the two prefix imbalance inequalities for Erdős #36."""

import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import pairwise
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_plateau_exchanges import require

N = 48
COUNT = N + 1
END = 3 * COUNT
WEIGHT = (1,) + (2,) * (N - 1) + (1,)
BINS = (0, 13, 27, 44, 64, 90, 125)
SCALE = 10**7


def add(row, src, factor):
    for j, v in src.items():
        row[j] = row.get(j, 0) + factor * v


def harmonic(seed, j):
    """The step sequence defines an exact positive semidefinite polygonal kernel."""
    y = [seed[(i * j) % (4 * N)] for i in range(4 * N)]
    c = [sum(v * y[(i + k) % (4 * N)] for i, v in enumerate(y)) for k in range(4 * N)]

    def area(k):
        # 6N² times the kernel integral on a square of side k/N.
        return 2 * sum(
            (3 * (k - i) - 1) * c[i] + (3 * (k - i) - 2) * c[(i + 1) % (4 * N)]
            for i in range(k)
        )

    h = (4 * N + j) // (2 * j)
    r = 4 * area(h) - area(2 * h)
    d = [2 * c[i] - c[i - h] - c[i + h] for i in range(N, -1, -1)]
    q = area(2 * N)
    for k in range(-5, 6):
        u = k * j
        row = {}
        for i, w in enumerate(WEIGHT):
            row[i] = -u * 24 * 12 * N * w * d[i]
            row[i + COUNT] = 24**2 * 12 * N * w * c[i]
            row[i + 2 * COUNT] = 24**2 * 12 * N * w * c[2 * N - i]
        yield row, 24**2 * q + u**2 * r, 24**3 * N**2 * c[0]


@lru_cache(None)
def fixed_rows(seed):
    # Each triple consists of the sparse coefficients, right side and common divisor.
    rows = []
    centers = [1] + [3 * i for i in range(1, N)] + [3 * N - 1]
    for i, x in enumerate(centers):
        rows.append(({2 * COUNT + i: 3 * N}, x, 3 * N))
    for e in (1, -1):
        rows.append(({0: 3 * N * e}, 1, 3 * N))
        for i in range(N):
            rows.append(
                ({i: -3 * N * e, i + 1: 3 * N * e}, centers[i + 1] - centers[i], 3 * N)
            )
    for j in range(1, 21):
        rows.extend(harmonic(seed, j))
    return tuple(rows)


def inequalities(seed, a, b):
    rows = list(fixed_rows(seed))
    # mu is sum WEIGHT[i] H_i / N and belongs to [a/200,b/200].
    rows.append(({i: 200 * w for i, w in enumerate(WEIGHT)}, b * N, 200 * N))
    rows.append(({i: -200 * w for i, w in enumerate(WEIGHT)}, -a * N, 200 * N))
    den = lcm(2 * N**3, 400 * N, 3, 4 * N * N, 80000)
    row = {}
    mass = {}
    for i, w in enumerate(WEIGHT):
        row[i] = -(a + b) * w * (den // (400 * N))
        row[i + COUNT] = i**2 * w * (den // (2 * N**3))
        row[i + 2 * COUNT] = (2 * N - i) ** 2 * w * (den // (2 * N**3))
        mass[i + COUNT] = mass[i + 2 * COUNT] = w
    rhs = 2 * den // 3 + den // (4 * N * N) - a * b * (den // 80000)
    rows.extend([(row, rhs, den), (mass, 2 * N, 2 * N)])
    return rows


def targets(a):
    # For the three large-moment intervals the constraints already contradict each other.
    if a >= 44:
        yield {}, 0, F(0)
        return
    for sign in (1, -1):
        yield {N: sign}, F(-13, 2), F(-229, 100) - F(1, 3 * N)
        for j in range(N):
            yield {N: sign, j: -sign}, -8, F(-71, 25) - F(7, 8 * N)


def check(rows, target, dual):
    vec, cap, goal = target
    den = 1
    last = -1
    for i, y in dual:
        require(type(i) is int and last < i < len(rows), "row order")
        require(type(y) is int and (i == len(rows) - 1 or y > 0), "dual sign")
        den = lcm(den, rows[i][2])
        last = i
    unit = den * SCALE
    coef = {i: x * unit for i, x in vec.items()}
    total = 0
    for i, y in dual:
        row, rhs, d = rows[i]
        y *= den // d
        add(coef, row, -y)
        total += y * rhs
    # |H| <= U,V <= 2P-|H|. Maximize the residual independently at each node.
    slope = cap * unit
    for i in range(COUNT):
        h, u, v = (coef.get(i + j * COUNT, 0) for j in range(3))
        slope += 2 * max(0, u) + 2 * max(0, v) + max(0, abs(h) - abs(u) - abs(v))
    for p in (F(25, 66), F(5, 12)):
        require(total + slope * p < goal * unit, "prefix dual failed")


def verify(data):
    seed = tuple(data[0])
    require(
        len(seed) == 4 * N and all(type(x) is int for x in seed) and any(seed), "seed"
    )
    count = 0
    for (a, b), witnesses in zip(pairwise(BINS), data[1:], strict=True):
        rows = inequalities(seed, a, b)
        for target, witness in zip(targets(a), witnesses, strict=True):
            check(rows, target, witness)
            count += 1
    return count


if __name__ == "__main__":
    data = json.loads((HERE / "prefix-imbalance.json").read_text())
    print("Checked", verify(data), "integer certificates for the prefix bounds.")

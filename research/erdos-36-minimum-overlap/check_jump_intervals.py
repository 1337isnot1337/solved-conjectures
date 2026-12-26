"""Exact tests for jump-intervals.md. Python 3.12, standard library only."""

import sys
from fractions import Fraction
from itertools import pairwise, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_run_propagation import counts, exchange, pairs, require, slopes, solve


def bracket(a, b, k):
    return sum(a[i] * b[i + k] for i in pairs(len(a), k))


def dot(a, b):
    return bracket(a, b, 0)


def rows(f, den, k):
    def val(i, blue):
        if not 0 <= i < len(f):
            return 0
        return den - f[i] if blue else f[i]

    h, w = [], []
    for i in range(len(f)):
        u = val(i + k + 1, True) - val(i + k, True)
        v = val(i - k - 1, False) - val(i - k, False)
        h.append(u + v)
        w.append(u - v)
    return h, w


def fractional():
    tests = 0
    for size in range(3, 10):
        for f in product(range(3), repeat=size):
            free = [i for i, x in enumerate(f) if x == 1]
            diffs = {i - j for i in free for j in free}
            zero = []
            for k in range(1, size):
                h, _ = rows(f, 2, k)
                zero.append(all(h[i] == 0 for i in free))
                if k >= 2 and zero[-2] and zero[-1]:
                    require(diffs.isdisjoint([k - 1, k, k + 1]), ("both zero", f, k))
                    tests += 1
    print("double zeros", tests)


def determinants():
    tests = 0
    for jumps in product((-1, 0, 1), repeat=5):
        if not any(jumps[:4]) or not any(jumps[1:]):
            continue
        nonzero = [x for x in jumps if x]
        if any(a == b for a, b in pairwise(nonzero)):
            continue
        det = []
        for t in (0, 1, 2):
            a, b, c = [
                (1 - 2 * t) * jumps[i] + t * (jumps[i - 1] + jumps[i + 1])
                for i in (1, 2, 3)
            ]
            det.append(a * c - b * b)
        require((not any(det)) == all(jumps), ("det", jumps))
        tests += 1
    print("incident patterns", tests)


def rank(vectors):
    return solve(vectors, [0] * len(vectors[0]))[1]


def parent(a, den=32):
    v = exchange(a, 1)
    f = [den * x + y for x, y in zip(a, v, strict=True)]
    return v, f, [i for i, x in enumerate(v) if x]


def check_rows(a, labels, den):
    v, f, free = parent(a, den)

    def jump(c):
        return a[c] - a[c - 1] if 0 < c < len(a) else 0

    def p(c):
        return (den - 2) * jump(c) + jump(c - 1) + jump(c + 1)

    result = []
    for j in labels:
        h, w = rows(f, den, j)
        r = [p(i + j + 1) + p(i - j) for i in free]
        q = [p(i - j) - p(i + j + 1) for i in free]
        require(
            [-h[i] for i in free] == r and [w[i] for i in free] == q, ("rows", a, j)
        )
        require(dot(r, [v[i] for i in free]) == 0, ("orthogonal", a, j))
        hr, wr = rows(f[::-1], den, -j - 1)
        require(
            hr[::-1] == [-x for x in h] and wr[::-1] == [-x for x in w], ("reversed", j)
        )
        result.append(r)
    return result


def ordinary(word, u, z, expected, dimensions):
    a = list(map(int, word))
    size = len(a)
    c = counts(a)
    m = max(c.values())
    contacts = [k for k in c if c[k] == m]
    covered = {
        p
        for k in contacts
        for i in pairs(size, k)
        if a[i] and not a[i + k]
        for p in (i, i + k)
    }
    require(sum(a) * 2 == size and len(covered) == size, ("coverage", word))
    v, f, free = parent(a)
    require(all(slopes(a, v, k) <= 0 for k in contacts), ("start", word))
    require(
        [k for k in c if bracket(f, [32 - x for x in f], k) == 32**2 * m] == z,
        ("knots", word),
    )
    require(
        all(bracket(f, [32 - x for x in f], k) <= 32**2 * m for k in c),
        ("parent", word),
    )
    require(
        all((t > 0 if i in free else t == 0) for i, t in enumerate(u)), ("support", u)
    )
    require(all(bracket(u, u, k) > 0 for k in z), ("pairs", word))
    labels = [
        j
        for j in range(1, size)
        if (j in z and j + 1 in z) or (-j in z and -j - 1 in z)
    ]
    r = check_rows(a, labels, 32)
    require([dot(row, [u[i] for i in free]) for row in r] == expected, ("odd", u))
    odd = []
    for s in range(1, size):
        odd.append(
            [
                (a[i + s] - x if i + s < size else 0) - (a[i - s] - x if i >= s else 0)
                for i, x in enumerate(a)
            ]
        )
    _, odd_rank = solve(odd, u)
    initial = rank([[rows(a, 1, j)[0][i] for i in free] for j in labels])
    require((odd_rank, initial, rank(r)) == dimensions, ("ranks", word))
    # Restrict the odd span by setting all inactive coordinates to zero.
    off = [[column[i] for column in odd] for i in range(size) if i not in free]
    restricted = [[dot(row, [column[i] for i in free]) for column in odd] for row in r]
    require(
        rank(off + restricted) - (rank(off) if off else 0) == len(labels),
        ("supported rank", word),
    )
    cuts = [i for i in range(1, size) if a[i] != a[i - 1]]
    remaining = set(labels)
    steps = []
    while remaining:
        cut, incident = next(
            (i, b)
            for i in cuts
            if (
                b := sorted(
                    j for j in remaining if any(j - 1 <= d - i <= j + 2 for d in cuts)
                )
            )
        )
        require(
            rank(
                [
                    [r[labels.index(j)][free.index(i)] for i in (cut - 1, cut)]
                    for j in incident
                ]
            )
            == len(incident),
            ("deletion", cut, incident),
        )
        remaining.difference_update(incident)
        steps.append((cut, incident))
    twice = [x for x in a for _ in range(2)]
    cols = [exchange(twice, s) for s in range(1, 2 * size)]
    direction = [q for x in u for q in (-x, x)]
    coeff, _ = solve(cols, direction)
    for power in range(6, 65):
        den = 1 << power
        w = [
            Fraction(1, size) - Fraction(s == 2, 32) - h / den
            for s, h in enumerate(coeff, 1)
        ]
        red = [x * (den // 32) + y for x, t in zip(f, u, strict=True) for y in (-t, t)]
        if min(w) < 0 or min(red) < 0 or max(red) > den:
            continue
        blue = [den - x for x in red]
        peak = max(bracket(red, blue, k) for k in range(1 - 2 * size, 2 * size))
        if peak >= 2 * den**2 * m:
            continue
        require(sum(red) == den * size, ("mass", word))
        require(
            all(
                den * (x + dot(w, row)) == y
                for x, row, y in zip(twice, zip(*cols, strict=True), blue, strict=True)
            ),
            ("ordinary", word),
        )
        print(
            "board",
            size,
            "peak",
            m,
            "to",
            Fraction(peak, 2 * den**2),
            "den",
            den,
            "min weight",
            min(w),
            "deletions",
            steps,
        )
        return
    raise ArithmeticError(("no amplitude", word))


def thirds(r, s):
    return [
        x * a + y * b
        for x, y in zip(r, s, strict=True)
        for a, b in ((1, 1), (-2, 0), (1, -1))
    ]


def family(j):
    c = j + 3
    v = c + j
    end = c + 2 * j + 2
    a = [int(i < c or i in (v - 1, v + 1, v + 3) or i >= end) for i in range(4 * j - 2)]
    require(sum(a) * 2 == len(a), ("balance", j))
    counts_a = counts(a)
    require(
        max(counts_a.values()) == j + 1
        and [k for k in counts_a if counts_a[k] == j + 1] == list(range(j - 2, j + 4)),
        ("family peak", j),
    )
    v1, f, free = parent(a)
    require(
        [slopes(a, v1, k) for k in range(j - 2, j + 4)] == [-2, 0, 0, 0, 0, -1],
        ("family slopes", j),
    )
    require(
        [bracket(v1, v1, k) for k in range(j - 1, j + 3)] == [1, 0, 0, 0],
        ("family aligned", j),
    )
    r = check_rows(a, [j, j + 1], 32)
    require(rank(r) == 1 and r[0] == [-t for t in r[1]], ("opposite rows", j))
    require(all(any(i + k in free for i in free) for k in range(j, j + 3)), ("pair", j))
    return a, f, free


def dependent():
    for j in range(8, 33):
        family(j)
    j = 9
    a, f, free = family(j)
    labels = (j, j + 1)
    size = len(a)

    def expand(z):
        full = [0] * size
        for i, t in zip(free, z, strict=True):
            full[i] = t
        return full

    x = expand([0, 0, 3870, -146, -3891, 4020, -3853, 0, 0, 0, 0])
    y = expand([1, 2, 1, 9, 47, 47, 9, 2, 1, 2, 3])
    blue = [32 - t for t in f]
    require(
        max(bracket(f, blue, k) for k in counts(a)) == 10 * 32**2
        and [k for k in counts(a) if bracket(f, blue, k) == 10 * 32**2] == [9, 10, 11],
        "fractional maxima",
    )
    require(
        all(bracket(x, x, k) == 0 and bracket(y, y, k) > 0 for k in range(9, 12)),
        "aligned inputs",
    )

    def n(k):
        return bracket(x, y, k) - bracket(y, x, k)

    require(n(j) - n(j + 2) == 12688, "mixed term")
    h = thirds(x, y)
    base = [t for t in f for _ in range(3)]
    b = [32 - t for t in base]

    def linear(g, k):
        return bracket(g, b, k) - bracket(base, g, k)

    def ac(k):
        return bracket(h, h, k)

    interiors = [3 * l + t for l in labels for t in (1, 2)]
    for k in range(3 * j, 3 * j + 7):
        require(linear(h, k) == 0, ("variation", k))
        if k % 3 == 0:
            require(ac(k) > 0, ("aligned", k))
    for l in labels:
        cross = n(l) - n(l + 1)
        loss = bracket(y, y, l) + bracket(y, y, l + 1)
        require(ac(3 * l + 1) + ac(3 * l + 2) == cross - loss, ("interior", l))
    avg = Fraction(sum(map(ac, interiors)), 4)
    require(avg > 0, ("average", avg))
    even = [exchange(a, s) for s in range(1, size)]
    odd = [
        [
            (a[i + s] - t if i + s < size else 0) - (a[i - s] - t if i >= s else 0)
            for i, t in enumerate(a)
        ]
        for s in range(1, size)
    ]
    solve(even, x)
    solve(odd, y)
    zero = [0] * size
    basis = [thirds(u, zero) for u in even] + [thirds(zero, u) for u in odd]
    off = [3 * i + t for i in range(size) if i not in free for t in (0, 2)]
    zeros = [[g[i] for i in off] for g in basis]
    columns = [
        row + [linear(g, k) for k in interiors]
        for row, g in zip(zeros, basis, strict=True)
    ]
    coeff, dim = solve(
        columns, [0] * len(off) + [32 * (ac(k) - avg) for k in interiors]
    )
    g = [dot(coeff, z) for z in zip(*basis, strict=True)]
    require(
        dim - rank(zeros) == 3
        and all(linear(g, k) == 32 * (ac(k) - avg) for k in interiors),
        "steering",
    )
    require(all(g[p] == 0 for p in range(len(g)) if p // 3 not in free), "support")
    triple = [t for t in a for _ in range(3)]
    columns = [exchange(triple, s) for s in range(1, 3 * size)]
    hcoef, _ = solve(columns, h)
    gcoef, _ = solve(columns, g)
    power = 22
    eta = Fraction(1, 1 << power)
    w = [
        Fraction(1, 3 * size)
        + Fraction(s % 3 == 0, size)
        - Fraction(s == 3, 32)
        - eta * u
        - eta**2 * v
        for s, (u, v) in enumerate(zip(hcoef, gcoef, strict=True), 1)
    ]
    require(min(w) >= 0, "positive coefficients")
    red = [
        Fraction(t, 32) + eta * u + eta**2 * v
        for t, u, v in zip(base, h, g, strict=True)
    ]
    require(min(red) >= 0 and max(red) <= 1, "thirds box")
    blue = [1 - t for t in red]
    peak = max(bracket(red, blue, k) for k in range(1 - len(red), len(red))) / 3
    require(
        sum(red) == 3 * size // 2
        and all(
            t + dot(w, row) == z
            for t, row, z in zip(triple, zip(*columns, strict=True), blue, strict=True)
        ),
        "thirds exchange",
    )
    require(
        10 - peak > Fraction(8, 10**12) and min(w) == Fraction(204095, 213909504),
        "reported margin",
    )
    require(
        [ac(k) for k in interiors] == [8571, -4891, -8245, 16053]
        and [ac(k) for k in (27, 30, 33)] == [448, 752, 448],
        "thirds values",
    )
    print(
        "dependent, average",
        avg,
        "power",
        power,
        "gap",
        10 - peak,
        "min weight",
        min(w),
        "aligned",
        [ac(k) for k in (27, 30, 33)],
        "inner",
        [ac(k) for k in interiors],
    )


if __name__ == "__main__":
    determinants()
    ordinary(
        "10100011111111000010010001",
        [
            57,
            1,
            1,
            1,
            0,
            1,
            1,
            0,
            0,
            0,
            0,
            0,
            0,
            6,
            9,
            0,
            0,
            1,
            1,
            1,
            54,
            3,
            1,
            0,
            1,
            1,
        ],
        [4, 8, 9, 10, 11, 12, 13],
        [31, 2, 33, 94, 27],
        (24, 4, 5),
    )
    ordinary(
        "100001001111101111110000000101",
        [
            1,
            1,
            0,
            0,
            1,
            1,
            2,
            1,
            1,
            0,
            0,
            0,
            1,
            4,
            2,
            0,
            0,
            0,
            0,
            4,
            1,
            0,
            0,
            0,
            0,
            0,
            1,
            1,
            1,
            1,
        ],
        [-6, 10, 11, 12],
        [7, 29],
        (28, 1, 2),
    )
    dependent()
    fractional()

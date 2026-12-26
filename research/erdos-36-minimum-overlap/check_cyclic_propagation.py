"""Exact checks for ordinary exchanges in cyclic-propagation.md."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_both_signs import directions
from check_cell_transfers import columns, signatures
from check_end_depths import endpoint_counts, moved_peak
from check_real_exchange_cutoff import corr, exchange, require, slope


def mixed(u, v, k):
    return corr(u, v, k) + corr(v, u, k)


def boundary(a, b, q, s):
    size = len(a)
    end = size - 1
    require(1 <= s <= q <= end, "boundary indices")

    def at(c, i):
        return c[i] if 0 <= i < size else 0

    return sum(
        a[size - s + i] * at(b, q + i)
        + b[s - 1 - i] * at(a, end - q - i)
        - a[i] * b[q - s + i]
        - b[end - i] * a[end - q + s - i]
        for i in range(s)
    )


def replay(a, path, t_inv):
    top = max(path)
    den = t_inv**top
    heights = [den * x for x in a]
    for deg, v in path.items():
        for j, y in enumerate(v):
            heights[j] += t_inv ** (top - deg) * y
    return moved_peak(heights, den)


def polynomial(a, path, k):
    poly = Counter()
    for i, x in path.items():
        poly[i] += slope(a, k, x)
        for j, y in path.items():
            poly[i + j] -= corr(x, y, k)
    return {i: y for i, y in poly.items() if y}


def leading(a, path, k):
    return min(polynomial(a, path, k).items())


def inspect(a, stats, short=False):
    size = len(a)
    end = size - 1
    n = size // 2
    require(sum(a) == n and a[0] == 1 and a[-1] == 0, "hypotheses")
    b = [1 - x for x in a]
    h = [b[j] + a[end - j] for j in range(size)]
    counts = {k: corr(a, b, k) for k in range(-size, size + 1)}
    m = max(counts.values())
    knots = [k for k, c in counts.items() if c == m]

    def deficit(k, s):
        return 2 * m - counts.get(k - s, 0) - counts.get(k + s, 0)

    tail = exchange(a, end)
    p = 2 if short else 5
    offset = 0 if short else 2
    w = [p * x + (p + 1) * y for x, y in zip(exchange(a, 1), tail)]
    g = [2 - x for x in h]
    radii = {}
    expected = {}
    eligible = True
    for k in knots:
        stats["contacts"] += 1
        first = -2 * p * deficit(k, 1) + (
            -p * h[k - 1] - h[k] if k > 0 else (p + 1) * g[-k]
        )
        require(slope(a, k, w) == first, "linear term")
        r = 0
        if k < 0:
            j = -k
            while deficit(k, r + 1) == 0:
                r += 1
            if r == 0:
                eligible &= 2 * deficit(k, 1) > g[j]
            else:
                eligible &= g[j] == 0 and deficit(k, r + 1) > g[j - r] + g[j + r]
                if short:
                    eligible &= g[j - r] == g[j + r] == 0
        else:
            while deficit(k, r + 1) == 0 and h[k - r - 1] == h[k + r] == 0:
                r += 1
        radii[k] = r
        if r == 0:
            expected[k] = (1, first)

    depth = max(radii.values())
    require(depth < n, "depth")
    u = {
        s: [x + y for x, y in zip(exchange(a, s), exchange(a, size - s))]
        for s in range(1, depth + 1)
    }
    for k, r in radii.items():
        if k < 0 and not eligible:
            continue
        require(
            (r == 0 and expected[k][1] < 0) or (r > 0 and slope(a, k, w) == 0), "radius"
        )
        j = abs(k)
        for s in range(1, r + 1):
            v = u[s]
            left = j - s
            boundary_left = (
                g[left] if s == 1 else -b[1] * a[left] - a[end - 1] * b[end - left]
            )
            for q in (j - 1, j, j + 1):
                edge = boundary(a, b, q, s) if k > 0 else boundary(b, a, q, s)
                lag = q if k > 0 else -q
                require(slope(a, lag, v) == edge - 2 * deficit(lag, s), "cyclic slope")
                if k > 0:
                    want = -h[j - s - 1] if q == j - 1 else 0
                else:
                    want = {j - 1: boundary_left, j: 0, j + 1: g[j + s]}[q]
                require(edge == want, "edge simplification")
            require(slope(a, k, v) == 0, "zero slope")
            d = deficit(k, s + 1)
            if k > 0:
                base = 2 * (d + h[j - s - 1])
                extra = h[j + s]
            else:
                loss = g[j - s] + g[j + s]
                correction = g[left] - boundary_left
                require(
                    correction >= 0
                    and (correction == 0 or (s == r and s > 1 and not short)),
                    "boundary correction",
                )
                base = 2 * (d - loss) + correction
                extra = -loss
            require(mixed(u[1], v, k) == base and mixed(tail, v, k) == extra, "factors")
            cross = p * base + extra
            require(mixed(w, v, k) == cross, "mixed term")
            require((cross > 0) == (s == r), "first nonzero cross")
            if s == 1:
                square = p * p * base // 2 + p * extra
                require(corr(w, w, k) == square and (square > 0) == (s == r), "square")
            for i in range(1, r + 1 - s):
                if k > 0 or short or i + s < r:
                    require(mixed(v, u[i], k) == 0, "earlier products")
            if s == r:
                expected[k] = (2, -square) if r == 1 else (2 * r + offset + 1, -cross)

    path = {1: w, **{2 * s + offset: u[s] for s in range(2, depth + 1)}}
    if eligible:
        stats["eligible"] += 1
        stats["deep"] += int(depth > 0)
        stats["negative"] += int(any(k < 0 and r > 0 for k, r in radii.items()))
        for k in knots:
            require(leading(a, path, k) == expected[k] and expected[k][1] < 0, "order")
        t_inv = 2 * size * (size + 11) * (size + 12)
        require(replay(a, path, t_inv)[0] < Fraction(m, n), "full signed peak")
    return m, knots, eligible, radii, path


def examples():
    for word, negative, positive, t_inv, value in (
        (
            "100110101111111000000100011010",
            [-6],
            [1, *range(6, 17)],
            8,
            Fraction(751618963, 1610612736),
        ),
        (
            "101100101111111000000100001110",
            [-5, -4],
            [4, 5, *range(7, 17)],
            16,
            Fraction(1970324830617599, 4222124650659840),
        ),
    ):
        a = list(map(int, word))
        m, knots, eligible, radii, path = inspect(a, Counter(), True)
        require(
            m == 7 and eligible and knots == negative + positive, "example contacts"
        )
        require(endpoint_counts(a, knots) == (15, 15), "endpoint coverage")
        require(max(radii.values()) == radii[12] == 3, "central radius")
        require(leading(a, path, 12) == (7, -6), "seventh degree")
        require(
            replay(a, path, t_inv) == (value, [12]) and value < Fraction(7, 15), "peak"
        )
        cols = columns(a)
        strict = [
            i for i, v in enumerate(cols, 1) if max(slope(a, k, v) for k in knots) < 0
        ]
        require(strict == ([] if t_inv == 8 else [5, 6, 7]), "single slopes")
        sig = signatures(cols)
        require(len(sig[0]) == 1, "rank 28")
        z = [entry[0] for entry in sig]

        def dot(v, z=z):
            return sum(x * y for x, y in zip(z, v))

        require(all(dot(v) == 0 for v in cols), "annihilator")
        x, y = directions(a)
        require(dot(x) == dot(y) != 0, "every mixture misses the span")
        print(word, "normal product", dot(x), "peak", value)

    for q in (1, 2, 3, 4, 7, 12):
        a = [int(bit) for bit in "111100110000" for _ in range(q)]
        m, knots, eligible, radii, path = inspect(a, Counter(), True)
        require(
            m == 4 * q and eligible and knots == [*range(2 * q, 4 * q + 1), 8 * q],
            "dilation",
        )
        require(
            radii[3 * q] == q
            and leading(a, path, 3 * q)[0] == (2 if q == 1 else 2 * q + 1),
            "order",
        )

    for q in (1, 2, 3, 4, 6):
        a = [int(bit) for bit in "100001101000110011111111010000" for _ in range(q)]
        m, knots, eligible, radii, path = inspect(a, Counter(), True)
        require(
            eligible
            and m == 7 * q
            and knots
            == [
                *range(-11 * q, -9 * q + 1),
                *range(2 * q, 4 * q + 1),
                *range(6 * q, 7 * q + 1),
                9 * q,
            ],
            "both signed runs",
        )
        require(endpoint_counts(a, knots) == (15 * q, 15 * q), "dilated endpoints")
        require(
            radii[-10 * q] == q
            and leading(a, path, -10 * q)[0] == (2 if q == 1 else 2 * q + 1),
            "negative orders",
        )
        if q == 1:
            require(
                all(max(slope(a, k, v) for k in knots) >= 0 for v in columns(a)),
                "single distance",
            )
    a = list(map(int, "100011000111111101100000011010"))
    m, knots, eligible, radii, path = inspect(a, Counter())
    require(m == 7 and eligible and radii[-3] == radii[10] == 1, "two signs")
    require(leading(a, path, -3) == (2, -15), "endpoint penalty")
    require(endpoint_counts(a, knots) == (15, 15), "endpoint test")


def negative_boundary_examples():
    for word, j, edges, mixed_value, change in (
        ("10000000111101001111101100", 6, [0, 0, 1], 5, {7: -23, 12: -2}),
        ("10000011100110110001111010", 4, [-1, 0, 1], 6, {7: -28, 12: -8}),
    ):
        a = list(map(int, word))
        b = [1 - x for x in a]
        m, knots, eligible, radii, path = inspect(a, Counter())
        require(
            eligible and m == 7 and radii[-j] == 2 and set(path) == {1, 6},
            "deep negative contact",
        )
        require(
            [k for k in knots if k < 0] == list(range(-j - 2, -j + 3)), "negative run"
        )
        require(a[j - 2] + b[-1 - (j - 2)] == 1, "nonzero left penalty")
        require(
            [boundary(b, a, q, 2) for q in (j - 1, j, j + 1)] == edges, "swapped edges"
        )
        u1 = [x + y for x, y in zip(exchange(a, 1), exchange(a, len(a) - 1))]
        require(mixed(u1, path[6], -j) == mixed_value, "corrected product")
        require(polynomial(a, path, -j) == change, "entire polynomial")
        if j == 4:
            require(knots == [-6, -5, -4, -3, -2, 2, 3], "all contacts")
            require(endpoint_counts(a, knots) == (13, 13), "negative boundary coverage")


def main():
    stats = Counter()
    for n in range(1, 10):
        for ones in combinations(range(1, 2 * n - 1), n - 1):
            red = {0, *ones}
            inspect([int(i in red) for i in range(2 * n)], stats)
            stats["words"] += 1
    print(stats, flush=True)
    require(
        stats
        == Counter(words=17577, contacts=34656, eligible=17305, deep=162, negative=52),
        "census",
    )
    examples()
    negative_boundary_examples()


if __name__ == "__main__":
    main()

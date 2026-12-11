"""Finite checks for adding triangles at several vertices. Use assertions."""

from collections import Counter
from itertools import combinations
from random import Random

# Skolem position pairs for a few block orders.
BLOCKS = {
    1: [(1, 2)],
    4: [(1, 4), (2, 6), (3, 5), (7, 8)],
    5: [(2, 3), (6, 8), (7, 10), (1, 5), (4, 9)],
    8: [(1, 3), (2, 7), (4, 10), (5, 12), (6, 14), (8, 11), (9, 13), (15, 16)],
    16: [
        (1, 3),
        (2, 6),
        (4, 9),
        (5, 8),
        (7, 21),
        (10, 19),
        (11, 22),
        (12, 25),
        (13, 28),
        (14, 30),
        (15, 23),
        (16, 26),
        (17, 29),
        (18, 24),
        (20, 27),
        (31, 32),
    ],
}

# Zero-based left endpoints that change on increasing the tail size by one.
# A position partition and all differences are verified before use.
CHANGES = {
    3: [{11: 1, 8: 6, 6: 9}, {12: 4, 4: 11, 9: 9, 6: 2}, {13: 7, 7: 10, 5: 0}],
    12: [
        {38: 14, 14: 28, 21: 0, 25: 25},
        {39: 15, 15: 21, 21: 30, 18: 0},
        {40: 11, 36: 17, 21: 34, 17: 30},
    ],
    15: [
        {47: 16, 16: 32, 24: 0, 31: 31},
        {48: 1, 40: 24, 32: 34, 24: 9, 17: 0},
        {49: 16, 47: 21, 21: 42},
    ],
    27: [
        {83: 28, 28: 56, 42: 0, 55: 55},
        {84: 30, 30: 52, 52: 8, 63: 41, 41: 71},
        {85: 2, 71: 42, 57: 59, 42: 16, 29: 0},
    ],
}

CORES = [
    [(0, 1, 3)],
    [(0, 8, 12), (0, 10, 11), (0, 6, 9), (0, 5, 7)],
    [(0, 8, 12), (12, 3, 9), (8, 1, 6), (0, 10, 11)],
    [(0, 8, 12), (12, 1, 2), (2, 5, 11), (11, 4, 6)],
]


def check_parameters(r, total, largest):
    """Test the sufficient bound with arbitrary-size integers."""
    assert r > 0 and 2200 * r <= largest <= total <= (2 * r + 1) * largest
    n = r + total
    mod = max(3, (total + largest - 1) // largest)
    while mod % 8 not in (1, 3):
        mod += 1
    q = (mod - 1) // 2
    assert q >= 1 and q % 4 in (0, 1) and total <= mod * largest
    assert mod <= 2 * r + 5 and mod * largest <= 3 * total
    z = (50 * r + 3) // 4
    z += (-(2 * n + 1) * pow(16, -1, mod) - z) % mod
    b = 4 * z
    assert 50 * r <= b < 50 * r + 4 * mod
    assert b <= 440 * r
    L, rem = divmod(2 * n + 4 * b + 1, mod)
    assert not rem and L % 2 == 1 and L >= 18 * b + 3
    s = L // 2
    tail = s - 3 * b
    assert tail >= 6 * b + 1 and ((tail + b) % 4 < 2) == (n % 4 < 2)
    reserved = b - r + tail
    assert 0 <= reserved <= largest
    assert n == b + tail + q * L and q * L == total - reserved


def tail_sequences(c):
    m = 2 * c + 1
    left = {m + 2 * u % m - u: u for u in range(m)}
    for update in [{}] + CHANGES[c]:
        left.update(update)
        t = len(left)
        pairs = [(a + 1, a + i + 1) for i, a in left.items()]
        slots = set(range(1, 2 * t + 1))
        if (t + c // 3) % 4 in (2, 3):
            slots.remove(2 * t)
            slots.add(2 * t + 1)
        assert {z for pair in pairs for z in pair} == slots
        assert set(left) == set(range(c + 1, c + t + 1))
        yield pairs


def check(core, q, tail, shifts):
    b = len(core)
    c = 3 * b
    s = c + len(tail)
    L = 2 * s + 1
    n = b + q * L + len(tail)
    N = n + 2 * b
    assert N == q * L + s and s >= 3 * c + 1 and q % 4 in (0, 1)
    assert len(shifts) == q * L and shifts == sorted(shifts)
    vertices = set().union(*core)
    assert set(shifts) <= vertices and len(vertices) == 2 * b + 1
    assert 0 in vertices and max(vertices) <= c
    seen = {0}
    edges = Counter()
    counts = Counter()

    def add(x, u, v, original=False):
        assert x in vertices and x in seen
        assert u != v and u not in seen and v not in seen
        assert min(u, v) > 0 and max(u, v) <= 3 * n + (n % 4 >= 2)
        seen.update((u, v))
        edges.update(abs(y - z) for y, z in combinations((x, u, v), 2))
        if not original:
            counts[x] += 1

    for tri in core:
        add(*tri, original=True)
    assert edges == Counter(range(1, c + 1))
    for u, v in tail:
        add(0, v - u, N + 2 * q * L + v)
    pairs = sorted(BLOCKS[q], key=lambda p: p[1])
    slots = set()
    indices = set()
    for k, (U, V) in enumerate(pairs):
        for j in range(-s, s + 1):
            x = shifts[k * L + (2 * j) % L]
            left = (U - 1) * L + 1 + j % L
            right = (V - 1) * L + 1 + (2 * j) % L
            i = right - left
            assert i == (V - U) * L + j
            slots.update((left, right))
            indices.add(i)
            extra = N + left if j >= 0 else i
            add(x, x + extra, x + N + right)
    assert slots == set(range(1, 2 * q * L + 1))
    assert indices == set(range(s + 1, N + 1))
    assert counts == Counter(shifts) + Counter({0: len(tail)})
    target = Counter(range(1, 3 * n + 1))
    if n % 4 >= 2:
        del target[3 * n]
        target[3 * n + 1] = 1
    assert len(seen) == 2 * n + 1
    assert edges == target
    return n


def windmill(order, left):
    return [(0, order + a, order + a + i) for i, a in enumerate(left, 1)]


def main():
    rng = Random(942178)
    parameters = 0
    for r in [*range(1, 121), 10**5, 10**15]:
        for w in (2200 * r, 2200 * r + 1, 10**50 + r):
            for v in (
                w,
                w + 1,
                (2 * r + 1) * w,
                *[rng.randrange(w, (2 * r + 1) * w + 1) for _ in range(30)],
            ):
                check_parameters(r, v, w)
                parameters += 1
    print("Parameter checks", parameters)
    cases = Counter()
    total = 0
    for core in CORES + [
        windmill(5, [2, 6, 7, 1, 4]),
        windmill(9, [6, 14, 15, 13, 4, 2, 5, 3, 1]),
    ]:
        labels = sorted({z for tri in core for z in tri})
        c = 3 * len(core)
        for tail in tail_sequences(c):
            s = c + len(tail)
            L = 2 * s + 1
            for q in BLOCKS:
                free = q * L
                cuts = [0, c - 1, c, c + 1, s, s + 1, L - 1, L, L + 1, free - 1, free]
                splits = [
                    [0] * t + [max(labels)] * (free - t)
                    for t in sorted(set(cuts))
                    if t <= free
                ]
                splits.append(sorted(labels[i % len(labels)] for i in range(free)))
                splits.append(sorted(rng.choices(labels, k=free)))
                for shifts in splits:
                    n = check(core, q, tail, shifts)
                    cases[n % 4] += 1
                    total += n
    print("Complete labellings by residue", dict(sorted(cases.items())))
    print("Triangles checked", total)


if __name__ == "__main__":
    main()

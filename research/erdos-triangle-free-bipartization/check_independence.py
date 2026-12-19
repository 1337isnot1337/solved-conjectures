"""Exact five-draw check for the independence bound. Run with Python 3.10+."""

import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

FILE = Path(__file__).with_name("independence.json")
VERTICES = range(5)
PAIRS = [(i, j) for j in VERTICES for i in range(j)]
MASK = {(i, j): 1 << k for k, (i, j) in enumerate(PAIRS)}
MASK.update({(j, i): MASK[i, j] for i, j in PAIRS})
TRIANGLES = [
    MASK[i, j] | MASK[j, k] | MASK[i, k] for i, j, k in combinations(VERTICES, 3)
]


def edge(g, i, j):
    return int(bool(g & MASK[i, j]))


def images(g, c, fix=False, swap=True):
    n = len(c)
    edges = [(i, j) for i, j in PAIRS if j < n and edge(g, i, j)]
    for p in permutations(range(n)):
        if fix and p[0] != 0:
            continue
        h = sum(MASK[tuple(sorted((p[i], p[j])))] for i, j in edges)
        y = [0] * n
        for i in range(n):
            y[p[i]] = c[i]
        yield h, tuple(y)
        if swap:
            yield h, tuple(3 - t if t else 0 for t in y)


def orbits():
    seen = set()
    for g in range(1 << len(PAIRS)):
        if any(g & t == t for t in TRIANGLES):
            continue
        for c in product(range(3), repeat=5):
            if (g, c) in seen:
                continue
            if any(c[i] == c[j] == 0 and edge(g, i, j) for i, j in PAIRS):
                continue
            orbit = set(images(g, c))
            seen.update(orbit)
            yield orbit


def root(g, c, r):
    return (g % (1 << (r * (r - 1) // 2))) * 4**r + sum(c[i] * 4**i for i in range(r))


def flag(g, c, r, free):
    def code(p):
        a = 0
        for i in range(r):
            for j in p:
                a = 2 * a + edge(g, i, j)
        for i, j in combinations(p, 2):
            a = 2 * a + edge(g, i, j)
        for i in p:
            a = 4 * a + c[i]
        return a

    return min(map(code, permutations(free)))


def scorer(data):
    assert data["percent"] == 47
    linear = defaultdict(list)
    for tag, key, wt in data["linear"]:
        assert tag in ("al", "ah", "min", "max", "mono", "side", "stat")
        assert tag == "stat" or wt >= 0
        r = 3 if tag in ("side", "stat") else 4
        g = key // 4**r
        c = tuple(key // 4**i % 4 for i in range(r))
        for h, y in set(images(g, c, fix=(r == 4), swap=(tag != "stat"))):
            linear[r, tag == "stat", root(h, y, r)].append((tag, wt))

    cuts = defaultdict(list)
    for r, key, plus, zero, wt in data["cuts"]:
        assert 0 <= r <= 3 and wt >= 0
        assert not set(plus).intersection(zero)
        signs = defaultdict(lambda: -1, {u: 1 for u in plus})
        signs.update({u: 0 for u in zero})
        cuts[r, key].append((wt, signs))

    squares = defaultdict(list)
    for desc, types, rows in data["squares"]:
        tag, r, key, *vertex = desc
        if tag == "core":
            assert r in (1, 3)
            k = (5 - r) // 2
        elif tag in ("side", "high"):
            assert r == 1
            k = 1
        else:
            assert tag in ("al", "ah", "min", "max", "mono") and r in (0, 2)
            k = (4 - r) // 2
        if tag in ("min", "max", "mono"):
            assert len(vertex) == 1 and 0 <= vertex[0] < r
        else:
            assert not vertex
        assert types and len(types) == len(set(types))
        assert rows and all(len(v) == len(types) for v in rows)
        columns = dict(zip(types, zip(*rows)))
        entries = {
            (i, j): sum(a * b for a, b in zip(x, y))
            for i, x in columns.items()
            for j, y in columns.items()
        }
        squares[r, key].append((k, tag, vertex[0] if vertex else 0, entries))

    def score(g, c):
        # Each multiplier is evaluated in hundredths.
        def factor(tag, i=0):
            if tag == "core":
                return 100
            if tag == "al":
                return 100 * (c[4] == 0) - 47
            if tag == "ah":
                return 50 - 100 * (c[4] == 0)
            if tag == "min":
                return 100 * edge(g, i, 4) - 16
            if tag == "max":
                return 100 * ((c[4] == 0) - edge(g, i, 4))
            if tag == "mono":
                return 100 * edge(g, i, 4) * (1 - 2 * (c[i] == c[4] != 0))
            if tag == "high":
                return 32 - 100 * edge(g, 3, 4)
            if tag == "side":
                return 100 * edge(g, 3, 4) * (c[3] != 0 and c[4] != 0) - 8
            assert tag == "stat"
            return 100 * edge(g, 3, 4) * (c[3] == c[4] != 0) + 16 * (c[3] == 0) - 8

        result = 0
        for r, hidden in ((4, False), (3, False), (3, True)):
            y = tuple(int(t != 0) for t in c) if hidden else c
            for tag, wt in linear[r, hidden, root(g, y, r)]:
                result += wt * factor(tag)

        for r in range(4):
            key = root(g, c, r)
            if not squares.get((r, key)) and not cuts.get((r, key)):
                continue
            flags = {}
            for k, tag, i, entries in squares[r, key]:
                if k not in flags:
                    flags[k] = (
                        flag(g, c, r, range(r, r + k)),
                        flag(g, c, r, range(r + k, r + 2 * k)),
                    )
                result += entries[flags[k]] * factor(tag, i)
            if cuts.get((r, key)):
                left = flag(g, c, r, (r,))
                right = flag(g, c, r, (r + 1,))
                for wt, signs in cuts[r, key]:
                    a, b = signs[left], signs[right]
                    if a or b:
                        result += wt * (100 * edge(g, r, r + 1) * (1 + a * b) - 16)
        return result

    return score


def main():
    if not __debug__:
        raise RuntimeError("Run without -O. Assertions are required.")

    def integers(v):
        return type(v) is int or isinstance(v, str) or (
            isinstance(v, list) and all(integers(x) for x in v)
        )

    data = json.loads(FILE.read_text())
    assert all(integers(x) for x in data.values())
    score = scorer(data)
    largest = None
    total = 0
    count = 0
    for orbit in orbits():
        total += len(orbit)
        count += 1
        mean = Fraction(sum(score(g, c) for g, c in orbit), 100 * len(orbit))
        if largest is None or mean > largest:
            largest = mean
        assert mean < 0, (mean, min(orbit))
    assert (count, total) == (469, 67017)
    print("orbits", count, "labelled states", total)
    print("largest average", largest)


if __name__ == "__main__":
    main()

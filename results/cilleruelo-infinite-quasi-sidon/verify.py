"""Finite checks for the infinite sequence proof. Run with assertions enabled."""

from collections import defaultdict
from itertools import combinations, product
from math import gcd


def fibers(p, a, b):
    out = defaultdict(list)
    for x, y in product(range(p), repeat=2):
        out[(x + y) % p, (a * x * x + b * y * y) % p].append((x, y))
    return out


def binary_rows(p, a, b):
    # Find all ambiguous pairs by direct evaluation, without the root formula.
    edges = []
    stars = [set() for _ in range(p)]
    forbidden = [set() for _ in range(p)]
    for points in fibers(p, a, b).values():
        if len(points) == 1:
            continue
        (x, y), (u, v) = points
        assert x != u and y != v
        e = len(edges)
        stars[x].add(e)
        stars[u].add(e)
        forbidden[y].add(e)
        forbidden[v].add(e)
        edges.append((x, u))
    assert all(len(s) == p - 1 for s in stars + forbidden)
    assert max(len(s & t) for s in stars for t in forbidden) <= 2

    # Keep the complete binary spans so this check needs no rank library.
    size = 1 << (p - 3)
    for blocked in forbidden + [set()]:
        spans = [{0} for _ in range(p)]
        rows = [0] * len(edges)
        for e, endpoints in enumerate(edges):
            if e in blocked:
                continue
            active = [spans[x] for x in endpoints if len(spans[x]) < size]
            if active:
                row = next(i for i in range(size) if all(i not in s for s in active))
                rows[e] = row
                for s in active:
                    s.update({i ^ row for i in s})
        for star in stars:
            # Distinguish all messages by the projected second-role bits.
            seen = {tuple((z & rows[i]).bit_count() % 2 for i in star)
                    for z in range(size)}
            assert len(seen) == size
    return len(edges)


def parabolas():
    total = 0
    for p in (7, 11, 13, 17, 19, 23, 29, 31):
        squares = {i * i % p for i in range(p)}
        valid = 0
        for q in sorted(set(range(1, p)) - squares):
            if q in {p - 1, p - 3, -pow(3, -1, p) % p}:
                continue
            c = (1 + q) * pow(2, -1, p) % p
            d = -(1 + pow(q, -1, p)) * pow(2, -1, p) % p
            left, right = fibers(p, c, -1), fibers(p, 1, d)
            overlap = left.keys() & right.keys()
            for side in (left, right):
                assert sum(len(side[z]) for z in overlap) == p
            if p <= 11 and valid == 0:
                for a, b in ((c, -1), (d, 1), (c, d)):
                    assert binary_rows(p, a, b) == p * (p - 1) // 2
            valid += 1
        assert valid
        total += valid
    print("quadratic character choices", total)


def fraction(w, n, parity, width):
    # Numerator over 2**(width+1), including the terminal bit.
    value = 1 << (width - n)
    for j in range(n):
        value |= (((w >> (2 * j + parity)) ^ j) & 1) << (width - j)
    return value


def words(n):
    t = 4**n
    return range(t, (3 * t + 1) // 2)


def binary_fractions(width=5):
    # Group by observed integer sum and by the exactly read fraction.
    # No grouping by the unknown smaller level or its word is allowed.
    checked = 0
    for large in range(width + 1):
        for parity in (0, 1):
            cases = defaultdict(list)
            for small in range(large + 1):
                for v in words(small):
                    exact = fraction(v, small, parity, width)
                    for w in words(large):
                        coarse = fraction(w, large, 1 - parity, width)
                        cases[w + v, exact].append((coarse, small))
                        checked += 1
            for entries in cases.values():
                entries.sort()
                for (x, n), (y, m) in zip(entries, entries[1:]):
                    assert m == n and (y - x) * 2**(n + 3) >= 2**(width + 1)
    print("word pairs in the two orders", checked)


def tag_assignments():
    count = 0
    for p, root in ((3, 2), (7, 3), (11, 2)):
        powers = [pow(root, a, p) for a in range(p - 1)]
        for i, j in combinations(range(min(p, 5)), 2):
            seen = set()
            for h, r in product(range(p - 1), repeat=2):
                s = (h + r) % (p - 1)
                if not s:
                    continue
                u, v = powers[h], powers[-r]
                for x, y in product(range(p), repeat=2):
                    for a, b in ((i, j), (j, i)):
                        t = (a * x + b * y + u + v) % p
                        k = (a * a * x + b * b * y + 2 * a * u + 2 * b * v) % p
                        seen.add((s, (x + y) % p, t, k, h % 2))
            assert len(seen) == 2 * (p - 1) * (p - 2) * p**2
            count += len(seen)
    print("tag sums", count)


def transition():
    # A small insertion. Force a real conflict between two different words.
    A, K, F = 1000, 16, 6
    B2 = (A * K) ** 2 // F**2
    b = 2707
    Q = b * F**2
    line = [0, 7, 14]
    diff = {x - y for x in line for y in line}
    second = {x - y for x in diff for y in diff}
    a = next(a for a in range(A, 2 * A) if gcd(a, Q) == 1
             and all(2 * A < (d * pow(a, -1, Q)) % Q < Q - 2 * A
                     for d in second if d))
    allowed = [w for n in (2, 3) for w in words(n)]
    shifts = {w: 0 for w in allowed}
    u, v = next((u, v) for u, v in product(allowed, repeat=2)
                if u != v and ((v - u) * A**2) % Q < A**2 // 100)
    shifts[u] = ((v - u) * A**2) % Q
    observed = defaultdict(list)
    for w, x, r in product(allowed, range(A // 100), line):
        value = A**2 * w + a * x + shifts[w] + r
        observed[value % Q].append((w, x, r))
        for y in (0, A * K // (F * 100) - 1):
            assert (value + F**2 * (B2 + b * y)) // (F**2 * B2) == 1
    neighbors = defaultdict(set)
    for entries in observed.values():
        assert len({w for w, _, _ in entries}) == len(entries)
        for (w, x, _), (v, y, _) in combinations(entries, 2):
            neighbors[w, x, v].add(y)
    assert neighbors and all(len(options) == 1 for options in neighbors.values())
    print("conflicts with unique competing index", len(neighbors))


if __name__ == "__main__":
    assert __debug__
    parabolas()
    tag_assignments()
    binary_fractions()
    transition()

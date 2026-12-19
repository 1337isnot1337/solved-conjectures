"""Finite cross-checks for the chain note. Requires Python 3.12+, no packages."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd


def paths(graph, start, end):
    def extend(path):
        if path[-1] == end:
            yield path
        else:
            for v in graph[path[-1]]:
                if v not in path:
                    yield from extend(path + (v,))

    return extend((start,))


def through(graph):
    for j in (2, 3):
        for p in paths(graph, 0, j):
            for q in paths(graph, 1, 5 - j):
                if set(p).isdisjoint(q):
                    yield len(p) + len(q) - 2


def end_lengths(graph, a, b):
    return {len(p) - 1 for p in paths(graph, a, b)}


def check_joins():
    # Ports 0,1 are left, 2,3 right. A rail triangle and a second
    # five-site graph give both through parities and both permutations.
    pieces = [
        [(0, 1), (0, 2), (1, 3), (0, 4), (4, 2)],
        [(0, 2), (1, 3), (0, 3), (1, 2), (1, 4), (3, 4)],
    ]
    graphs = []
    for edges in pieces:
        g = [set() for _ in range(5)]
        for a, b in edges:
            g[a].add(b)
            g[b].add(a)
        graphs.append(g)
    checks = 0
    for ids in product(range(2), repeat=3):
        a, b, c = (graphs[i] for i in ids)
        totals = set(through(b))
        assert gcd(*(z - min(totals) for z in totals)) in (1, 2)
        lhs = end_lengths(a, 2, 3)
        rhs = end_lengths(c, 0, 1)
        for swaps in product(range(2), repeat=2):
            for costs in product(range(3), repeat=4):
                # Build actual vertices, contracting zero joins first.
                labels = list(range(15))
                links = []
                for i in range(2):
                    for side in range(2):
                        u, v = 5 * i + 2 + side, 5 * i + 5 + (side ^ swaps[i])
                        w = costs[2 * i+side]
                        if w == 0:
                            labels[v] = u
                        elif w == 1:
                            links.append((u, v))
                        else:
                            z = 15 + 2 * i + side
                            links.extend([(u, z), (z, v)])
                graph = [set() for _ in range(19)]
                owned = {}
                for i, j in enumerate(ids):
                    for u, v in pieces[j]:
                        x, y = labels[5 * i + u], labels[5 * i + v]
                        assert y not in graph[x]
                        owned[x, y] = owned[y, x] = i
                        links.append((x, y))
                for x, y in links:
                    graph[x].add(y)
                    graph[y].add(x)
                # A spanning cycle uses both right ports in A and both
                # left ports in C. Exactly one arc joining A's right
                # ports lies in A. The other lies outside it and visits C.
                actual = set()
                direct, outside = [], []
                for p in paths(graph, 2, 3):
                    owners = {owned.get(e) for e in zip(p, p[1:])}
                    if owners == {0}:
                        direct.append(p)
                    if 0 not in owners and 2 in owners:
                        outside.append(p)
                for p in direct:
                    for q in outside:
                        if set(p[1:-1]).isdisjoint(q):
                            actual.add(len(p) + len(q) - 2)
                expected = {x + y + z + sum(costs)
                            for x, y, z in product(lhs, totals, rhs)}
                assert actual == expected, (ids, swaps, costs, actual, expected)
                checks += 1
    return checks


def pow2ceil(n):
    return 1 << (n - 1).bit_length()


def check_digits():
    digits, scale, count, tail = [0], 256, 1, 0
    small_pairs = 0
    for h in range(1, 65):
        radix = pow2ceil((12 * 3**h + h - 1) // h)
        last = 3 * (radix * h // (3 * (h + 1)))
        count *= last // 3 + 1
        assert scale - tail > count + 2
        if h <= 2:
            digits = [x + e * scale for e in range(0, last + 1, 3) for x in digits]
            assert len(digits) == count
            for i, j in combinations(range(count), 2):
                lo = digits[j] - digits[i] + 2
                assert pow2ceil(lo) > lo + j - i
                small_pairs += 1
        tail += scale * last
        scale *= radix
        assert count * 256 * 3**h <= scale <= count * 256 * 3**h * (h + 1)
    return small_pairs


def check_packing():
    for t in range(1, 81):
        density = Fraction(1)
        rows = pow2ceil(6 * t)
        for h in range(1, t + 1):
            columns = pow2ceil(256 * t*3**h)
            density = Fraction((rows + 2) // 3, rows) * density + Fraction(128, columns)
        assert density * 3**t < 3


if __name__ == "__main__":
    print("Mixed join checks:", check_joins())
    print("Digit examples through height 64, exhaustive end pairs at 1,2:", check_digits())
    check_packing()
    print("Exact packing recurrence through 80 levels passed.")

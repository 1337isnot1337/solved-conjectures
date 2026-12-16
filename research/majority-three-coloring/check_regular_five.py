"""Exact expectations and two finite obstructions for REGULAR.md."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def check_regular(graph):
    n = len(graph)
    for i, row in enumerate(graph):
        assert len(set(row)) == len(row) == 5 and i not in row
    assert Counter(y for row in graph for y in row) == {i: 5 for i in range(n)}


def check_expectations():
    # First class of size five. For a class of size b, compute the expected
    # number of its members with d successors in that class.
    for n in (13, 14, 15):
        def count(b, d):
            return Fraction(b * comb(5, d) * comb(n - 6, b - 1 - d), comb(n - 1, b - 1))

        x = count(5, 3) + count(5, 4)
        y = [count(n - 5, d) for d in range(6)]
        assert sum(y) == n - 5
        value = x + (y[5] if n == 13 else y[0] + (y[1] + y[5]) / 2)
        assert value == {13: Fraction(32, 33), 14: Fraction(134, 143), 15: Fraction(165, 182)}[n]
        print("order", n, "expectation", value)
    assert 8 * Fraction(comb(4, 3), comb(7, 3)) == Fraction(32, 35)


def check_sixteen():
    # For the two centers u and v, a and b indicate the two possible arcs
    # between them. They have c common successors away from the centers.
    # Interchanging u,v lets us assume a >= b.
    total_x = 16 * sum(comb(5, d) * comb(10, 5 - d) for d in (3, 4, 5))
    assert total_x == 8016
    for a, b in [(0, 0), (1, 0), (1, 1)]:
        row = []
        for c in range(6 - max(a, b)):
            l, r = 5 - a - c, 5 - b - c
            rest = 14 - l - r - c
            h = y = j = total = 0
            for x, z, i, m, f in product(range(2), range(2), range(l + 1), range(r + 1), range(c + 1)):
                t = 6 - x - z - i - m - f
                if not 0 <= t <= rest:
                    continue
                w = comb(l, i) * comb(r, m) * comb(c, f) * comb(rest, t)
                total += w
                p, q = a * z + i + f, b * x + m + f
                if x and z and min(p, q) >= 3:
                    h += w
                if not x and not z and p == q == 0:
                    y += w
                if (x, z, p, q) in [(1, 0, 2, 5), (0, 1, 5, 2)]:
                    j += w
            assert total == comb(16, 6)
            value = 3 * (h - y) - j
            assert value >= 6 * (a + b + c - 1)
            row.append(value)
        print("order 16, arcs between centers", a + b, row)
    bound = 9 * (total_x - comb(16, 6)) - 6 * (16 * comb(6, 2) - comb(16, 2))
    assert bound == -648
    print("order 16, total score at most", bound)


CUT = [
    (5, 10, 8, 9, 4), (6, 7, 9, 10, 11), (7, 4, 6, 11, 8), (4, 5, 11, 8, 7),
    (3, 2, 9, 10, 0), (0, 3, 10, 11, 9), (1, 0, 11, 8, 10), (2, 1, 8, 9, 3),
    (12, 13, 14, 0, 4), (12, 13, 14, 1, 5), (12, 13, 14, 2, 6), (12, 13, 14, 3, 7),
    (13, 0, 1, 4, 5), (14, 1, 2, 5, 6), (12, 2, 3, 6, 7),
]


def check_cut():
    check_regular(CUT)
    n = len(CUT)
    # The higher numbered endpoint accounts for each arc once.
    prior = [[y for y in range(x) for _ in range((y in CUT[x]) + (x in CUT[y]))]
             for x in range(n)]
    low = {}

    def search(word, cost, used):
        x = len(word)
        if x == n:
            counts = [sum(word[v] == word[w] for w in row) for v, row in enumerate(CUT)]
            assert sum(counts) == cost and word[0] != word[5]
            defects = [v for v, s in enumerate(counts) if s >= 3]
            if cost == 7:
                assert len(defects) == 1 and defects[0] >= 12
            low[word] = (cost, len(defects))
            return
        for c in range(min(used + 1, 3)):
            new = cost + sum(word[y] == str(c) for y in prior[x])
            if new <= 8:
                search(word + str(c), new, max(used, c + 1))

    search("", 0, 0)
    assert Counter(low.values()) == {(7, 1): 6, (8, 0): 8}
    assert {s for s in low if low[s][0] == 7} == {"000011112222" + format(i, "03b") for i in range(1, 7)}
    assert low["000011112222012"] == (8, 0)
    for source in range(n):
        seen = {source}
        for _ in range(n - 1):
            seen.update({y for x in seen for y in CUT[x] if (x, y) != (0, 5)})
        assert len(seen) == n
    print("cut orbits (cost, violations)", dict(Counter(low.values())))
    print("strongly connected after deleting 0 -> 5")


FIRST = [
    (3, 4, 6, 7, 9), (2, 4, 6, 8, 9), (0, 5, 7, 8, 11), (1, 2, 5, 7, 11),
    (3, 5, 6, 8, 10), (0, 1, 4, 9, 11), (2, 3, 8, 9, 11), (5, 6, 8, 9, 10),
    (0, 1, 3, 7, 10), (2, 3, 4, 10, 11), (0, 1, 2, 5, 6), (0, 1, 4, 7, 10),
]


def check_first():
    check_regular(FIRST)
    counts = Counter()
    for a in product((0, 1), repeat=len(FIRST)):
        hits = [sum(a[w] for w in row) for row in FIRST]
        inside = sum(a[v] == 1 and d > 2 for v, d in enumerate(hits))
        outside = sum(a[v] == 0 and d < 2 for v, d in enumerate(hits))
        counts[inside, outside] += 1
    assert sum(counts.values()) == 4096 and counts[0, 0] == 0 and counts[0, 1] == 125
    witness = "000001112221"
    for x, row in enumerate(FIRST):
        assert max(Counter(witness[y] for y in (x,) + row).values()) <= 3
    print("first classes", counts[0, 0], "with one outside failure", counts[0, 1])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_expectations()
    check_sixteen()
    check_cut()
    check_first()

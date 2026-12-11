"""Check the local table and cover arithmetic in UNIFORM.md using Python 3.

No use is made of tests for realizability by progressions. This checks the
local classification, not the global transversal argument or sharpness.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

PAIRS = ((1, 2), (3, 4), (5, 6))
STAR = tuple((0, *pair) for pair in PAIRS)
INTERNAL = tuple(product(*PAIRS))
CROSS = tuple(p for p in combinations(range(1, 7), 2) if p not in PAIRS)
SYMMETRIES = [(0, *a, *b, *c) for p in permutations(PAIRS)
              for a, b, c in product(*(permutations(pair) for pair in p))]


def canonical(pairs, triples):
    def relabel(rows, perm):
        return tuple(sorted(tuple(sorted(perm[v] for v in row)) for row in rows))
    return min((relabel(pairs, p), relabel(triples, p)) for p in SYMMETRIES)


def small_cover(edges, degree):
    # Size-two rows stand for edges with an unlabelled external third point.
    full = [v for v, d in degree.items() if d == 3]
    for lost in combinations(full, 3):
        meet = [set(e) for e in edges if set(e).intersection(lost)]
        for pick in combinations(set(range(7)).difference(lost), 3):
            if all(e.intersection(pick) for e in meet):
                return True
    return False


def classify():
    inside, outside = set(), set()
    total = 0
    for size in range(3):  # Three internal triples violate sparsity on 7 points.
        for triples in combinations(INTERNAL, size):
            if any(len(set(x).intersection(y)) != 1 for x, y in combinations(triples, 2)):
                continue  # two intersections violate linearity, zero gives F
            usable = [p for p in CROSS if not any(set(p) <= set(t) for t in triples)]
            for count in range(7):
                for pairs in combinations(usable, count):
                    edges = STAR + triples + pairs
                    degree = Counter(v for edge in edges for v in edge)
                    if max(degree.values()) > 3:
                        continue
                    adj = {p for e in triples for p in combinations(e, 2)} | set(pairs)
                    if any(adj.isdisjoint(combinations(t, 2)) for t in INTERNAL):
                        continue
                    if small_cover(edges, degree):
                        continue
                    if triples:
                        inside.add(canonical(pairs, triples))
                        total += 1
                    else:
                        # Also exclude internal triples in neighboring stars.
                        if any(all(tuple(sorted((v, x))) in adj for x in pair)
                               for pair in PAIRS for v in range(1, 7) if v not in pair):
                            continue
                        outside.add(canonical(pairs, triples))

    def decode(s):
        return tuple(tuple(map(int, pair)) for pair in s.split())

    rows = ("24 26 46", "14 24 26", "14 45 26", "14 36 24", "14 36 25 24")
    expected = {canonical(decode(row), ((1, 3, 5),)) for row in rows}
    triangles = canonical(decode("13 15 35 24 26 46"), ())
    if inside != expected or len(inside) != 5 or outside != {triangles}:
        raise ValueError((inside, outside))
    print(f"{total} labelled patterns with an internal triple, five symmetry classes")
    print("No internal triple here or at neighbors: two triangles")


# Maximize the deletion bounds at the upper endpoint of the eta interval.
ETA = Fraction(1, 16)
A, B, C, P, LIGHT = 105 - ETA, 119, 49, 480, 160
D = P - A - 3 * B


def possible(parent, paid, points, edges, ends, strict=True):
    """All (components, heavy, isolates) satisfying the two necessary bounds."""
    cases = set()
    for k in range(ends + 1):
        for h in range(k + 1):
            for i in range(ends + 1):
                if 2 * k - h + i > ends:
                    continue
                upper = parent + P * paid - A * (points + i) - B * edges + C * (k - 1)
                if upper > LIGHT * h or (not strict and upper == LIGHT * h):
                    cases.add((k, h, i))
    return cases


def require(condition, label):
    if not condition:
        raise ValueError(label)


def deletion_tests():
    require(B - 2 * C == 21 and A + B - C > LIGHT, "single edge and availability")
    require(P - A - C - 5 * (B - C) < 0 and B > C, "all degrees >= 5")
    require(possible(0, 1, 1, 4, 8) == {(4, 0, 0)}, "degree four")
    require(possible(D, 1, 1, 3, 6, strict=False) == {(k, 0, 0) for k in (1, 2, 3)},
            "cubic deletion")
    require(all(i == 0 for _, _, i in possible(21, 1, 1, 3, 6)), "cubic next to leaf")
    require(21 + P - 3 * A - 2 * B + C < 0, "two leaves")
    for edges, ends in ((3, 5), (4, 8)):
        require(not possible(36, 1, 2, edges, ends), "incompatible pair")
    # The replacement estimate is exactly 21 - 2 eta for all positive eta.
    require(D + 3 * A + B + C - P == 21 - 2 * ETA,
            "replacement")
    require(P - 2 * A - 2 * B >= 32 and D + C - 32 < 36, "private pair")
    require(B - C > 36 and 36 - (B - 2 * C) < 32, "redundant edge")
    # Initially the three deletions can leave at most 7-i components.
    allowed = {(i, k) for i in range(1, 7) for k in range(8 - i)
               if 3 * D + C * (k - 1) - A * i > 0}
    require(allowed == {(1, 3), (1, 4), (1, 5), (1, 6), (2, 5)}, "claw counts")
    require(3 * D + 4 * C - A < 146 < LIGHT, "claw lightness")
    require(3 * D + 2 * C - A < 48 < 2 * 32, "three components")
    require(48 + 3 * A + 4 * B - 2 * P < 0, "two full members")
    print("Deletion, replacement and claw bounds passed")


def cover_cases():
    for paid, edges in ((3, range(7, 10)), (4, [10]), (5, range(12, 15))):
        cases = set()
        for e in edges:
            t = 2 * paid
            ends = 3 * (e - t)
            cases.update((e, *case) for case in possible(0, paid, t, e, ends))
            require(not possible(0, paid - 1, t, e, ends), "smaller drop")
        expected = {(12, 3, 0, 0)} if paid == 5 else set()
        require(cases == expected, (paid, cases))
        print(f"{paid} covering {paid}: (edges, components, heavy, isolates) = {sorted(cases)}")


if __name__ == "__main__":
    classify()
    deletion_tests()
    cover_cases()

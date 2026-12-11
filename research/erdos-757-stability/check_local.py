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


def cover_cases():
    eta = Fraction(1, 32760)
    a, c = 13 - eta, Fraction(25, 4)
    for paid, edges in ((3, range(7, 10)), (4, [10]), (5, range(12, 15))):
        possible = []
        points = 2 * paid
        for e in edges:
            terminals = 3 * (e - points)
            for k in range(terminals + 1):
                for h in range(k + 1):
                    for i in range(terminals + 1):
                        if 2 * k - h + i > terminals:
                            continue
                        upper = 60 * paid - a * (points + i) - 15 * e + c * (k - 1)
                        if upper > 20 * h:
                            possible.append((e, k, h, i))
                            if upper > 20 * h + 60:
                                raise ValueError("smaller drop not excluded")
        expected = [(12, 3, 0, 0)] if paid == 5 else []
        if possible != expected:
            raise ValueError((paid, possible))
        print(f"{paid} covering {paid}: possible (edges, components, heavy, isolates) = {possible}")


if __name__ == "__main__":
    classify()
    cover_cases()

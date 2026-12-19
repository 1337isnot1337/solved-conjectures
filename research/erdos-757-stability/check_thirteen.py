"""Finite cross-checks for the seven-thirteenths argument. Python 3.12+."""

from collections import Counter
from itertools import chain, combinations, permutations, product


def check_counts():
    # Vertex deletion (2) with a critical edge at every contact.
    for slack in (-1, 0):
        for d in range(3, 12):
            for k, h, i in product(range(2*d+1), repeat=3):
                if h > k or 2*k-h+i > 2*d or 5*h > slack+9-3*d+k-3*i:
                    continue
                if d == 3:
                    assert h == i == 0 and k <= 3
                if slack < 0:
                    assert d <= 4 and (d < 4 or (h, i, k) == (0, 0, 4))
    # Deletion of two incompatible points in a tight subcubic system.
    for j in range(3, 7):
        for k, h, i in product(range(2*j+1), repeat=3):
            if h <= k and 2*k-h+i <= 2*j and 5*h <= 6-3*j+k-3*i:
                assert (j, k, h, i) == (3, 3, 0, 0)
    # Leaf and two neighbors. The contacts left in components are unavailable.
    for k, i, drop in product(range(5), range(5), range(3)):
        if k+i > 4 or (not k and i < 3):
            continue
        if 5*k <= 13*drop-19+k-3*i:
            assert drop == 2 and k == 1 and i <= 1
    print("Deletion counts checked")


def admissible(edges):
    if any(len(a & b) > 1 for a, b in combinations(edges, 2)):
        return False
    degree = Counter(chain.from_iterable(edges))
    if len(degree) != 10 or max(degree.values()) > 3:
        return False
    for x, d in degree.items():
        if d == 3:
            pairs = [e - {x} for e in edges if x in e]
            neighbors = set.union(*map(set, pairs))
            for t in product(*pairs):
                if set(t) in edges and neighbors-set(t) in edges:
                    return False
    return all(len(set().union(*part)) >= k+2
               for k in range(1, 8) for part in combinations(edges, k))


def minimum_covers(edges):
    for k in range(1, 8):
        covers = [set(t) for t in combinations(range(10), k)
                  if all(e.intersection(t) for e in edges)]
        if covers:
            return covers
    raise AssertionError("No cover")


def check_leaf():
    # Fix z,u,v as 0,1,2. The other edges through 1 and 2 share zero
    # or one vertex. The remaining four triples avoid 0,1,2.
    triples = list(map(frozenset, combinations(range(3, 10), 3)))
    candidates = Counter()
    tight = Counter()
    for shared, outer in enumerate(((2, 5, 6), (2, 3, 5))):
        start = tuple(map(frozenset, ((0, 1, 2), (1, 3, 4), outer)))
        for extra in combinations(triples, 4):
            edges = start + extra
            if not admissible(edges):
                continue
            candidates[shared] += 1
            covers = minimum_covers(edges)
            assert len(covers[0]) <= 4
            if len(covers[0]) < 4:
                continue
            assert shared == 1
            assert set().union(*covers) == set(range(10))
            forbidden = [pair for pair in combinations(range(10), 2)
                         if not any(set(pair) <= t for t in covers)]
            assert forbidden == [(0, 1), (0, 2)]
            # Canonical form with the distinguished leaf fixed.
            forms = []
            for swap, tail in product((False, True), permutations(range(6, 10))):
                label = (0, 2, 1, 3, 5, 4) if swap else (0, 1, 2, 3, 4, 5)
                label += tail
                forms.append(tuple(sorted("".join(sorted(str(label[x]) for x in e))
                                          for e in extra)))
            tight[(min(forms), len(covers))] += 1
    assert sorted(size for _, size in tight) == [32, 33]
    print("Admissible labeled completions, disjoint/shared", candidates[0], candidates[1])
    for (edges, covers), count in sorted(tight.items()):
        print("Tight", "012 134 235", *edges, "minimum covers", covers, "labelings", count)


if __name__ == "__main__":
    check_counts()
    check_leaf()

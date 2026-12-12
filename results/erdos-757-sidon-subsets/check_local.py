"""Ten-point leaf cases in the proof of the 13/24 bound. Python 3.12+."""

from collections import Counter
from itertools import chain, combinations, permutations, product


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
    assert candidates == {0: 372, 1: 318}
    assert tight == {(("367", "468", "479", "589"), 33): 24,
                     (("367", "468", "569", "789"), 32): 24}
    print("Admissible labeled completions, disjoint/shared", candidates[0], candidates[1])
    for (edges, covers), count in sorted(tight.items()):
        print("Tight", "012 134 235", *edges, "minimum covers", covers, "labelings", count)


if __name__ == "__main__":
    check_leaf()

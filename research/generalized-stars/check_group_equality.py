"""Bounded check for the eight-clique case of equality at cap eleven.

Fix the two complete five-sets. Enumerate additional four-sets, verify
their triple systems, and compare the relabelling orbits.
"""

from collections import Counter
from itertools import combinations, permutations
from math import comb


def subsets(s, k):
    return frozenset(map(frozenset, combinations(sorted(s), k)))


def shadow(family):
    return frozenset().union(*(subsets(f, 3) for f in family))


def target(n):
    return 15 * (n // 6) + comb(n % 6, 4)


C = frozenset(range(3))
P = frozenset(range(3, 7))
Q = frozenset([frozenset([3, 4]), frozenset([5, 6])])
CORE = frozenset().union(*(subsets(C | pair, 4) for pair in Q))


def candidates(n):
    """All target-size extra families under the four peripheral degree limits."""
    universe = frozenset(range(3, n))
    options = sorted(subsets(universe, 4), key=lambda f: (len(f & P), sorted(f)))
    costs = [len(f & P) for f in options]
    slots = Counter({p: 2 for p in P})

    def descend(start, need, chosen):
        if not need:
            yield frozenset(chosen)
            return
        for i in range(start, len(options) - need + 1):
            # This is the cheapest way to choose need members after skipping to i.
            if sum(costs[i:i + need]) > sum(slots.values()):
                break
            f = options[i]
            old = f & P
            if all(slots[p] for p in old):
                slots.subtract(old)
                yield from descend(i + 1, need - 1, chosen + [f])
                slots.update(old)

    yield from descend(0, target(n) - len(CORE), [])


def verify(family):
    """Check the entire triple system and recover the distinguished sets."""
    host = shadow(family)
    assert len(host) == 36
    vertices = frozenset(range(10))
    assert all(sum(v in e for e in host) <= 11 for v in vertices)
    assert frozenset(f for f in subsets(vertices, 4) if subsets(f, 3) <= host) == family
    assert len(family) == target(len(vertices))
    centre = frozenset(v for v in vertices if sum(v in f for f in family) == 8)
    assert centre == C
    assert max(sum(v in f for f in family) for v in vertices) == 8
    near = frozenset().union(*(f for f in family if f & centre))
    assert near - centre == P
    assert frozenset(f & P for f in family if f & centre and len(f & P) == 2) == Q
    z = vertices - near
    assert all(z | {p} in family for p in P)
    pairs = [f for f in family if not f & centre and len(f & P) == 2]
    assert len(pairs) == 2
    assert all(len(f & z) == 2 for f in pairs)
    matching = frozenset(f & P for f in pairs)
    assert frozenset().union(*matching) == P
    kind = matching == Q, pairs[0] & z == pairs[1] & z
    moments = {(True, True): 1128, (True, False): 1122,
               (False, True): 1104, (False, False): 1098}
    assert sum(len(f & g) ** 2 for f in family for g in family) == moments[kind]
    return kind


def orbit(extra):
    """Relabel P preserving Q and relabel the three outside points."""
    for p in permutations(sorted(P)):
        for z in permutations(range(7, 10)):
            labels = tuple(range(3)) + p + z

            def image(family):
                return frozenset(frozenset(labels[v] for v in f) for f in family)

            if image(Q) == Q:
                yield image(extra)


def check():
    # The gap below drops by twelve whenever six more vertices are added.
    assert [n for n in range(6, 18) if 8 * n - 8 >= 4 * target(n)] == [9, 10, 11]
    counts = Counter()
    classes = {}
    for n in [9, 10, 11]:
        for extra in candidates(n):
            counts[n] += 1
            assert n == 10
            key = verify(CORE | extra)
            classes.setdefault(key, set()).add(extra)
    assert [counts[n] for n in (9, 10, 11)] == [0, 27, 0]
    expected = {(True, True): 3, (True, False): 6, (False, True): 6, (False, False): 12}
    assert {kind: len(group) for kind, group in classes.items()} == expected
    print("Labelled completions at 9, 10, 11", [counts[n] for n in (9, 10, 11)])
    for kind, members in sorted(classes.items()):
        assert set(orbit(next(iter(members)))) == members
        print("Same matching, equal outsider pairs, orbit size", *kind, len(members))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this checker with assertions enabled.")
    check()

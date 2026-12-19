"""Exhaustive diagnostics of the triple reduction with up to five ground points."""

from functools import lru_cache
from itertools import combinations, product


@lru_cache(None)
def chromatic(n, edges):
    if not n:
        return 0
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    colour = {}

    def solve(k):
        if len(colour) == n:
            return True
        v = max((v for v in range(n) if v not in colour),
                key=lambda v: (len({colour[u] for u in adjacency[v] if u in colour}), len(adjacency[v])))
        used = {colour[u] for u in adjacency[v] if u in colour}
        for c in range(min(k, len(set(colour.values())) + 1)):
            if c not in used:
                colour[v] = c
                if solve(k):
                    return True
                del colour[v]
        return False

    return next(k for k in range(1, n+1) if solve(k))


def shadows(n, family):
    def project(i):
        return frozenset((e[0], e[i]) for e in family)

    def cut(bits):
        return frozenset((a, v) for a, b, c in family if bits[b] != bits[c] for v in (b, c))

    s = chromatic(n, project(1) | project(2))
    k = max(chromatic(n, cut((0,) + bits)) for bits in product((0, 1), repeat=n-1))
    return s, k


def shift_bound(n, family):
    # Distinct representatives only. Their unboundedness already suffices.
    best = 0
    for i, j in ((1, 2), (2, 1)):
        for bits in product((0, 1), repeat=n):
            pairs = sorted({(e[0], e[i]) for e in family if not bits[e[0]] and bits[e[j]]})
            edge = frozenset((u, v) for u, v in combinations(range(len(pairs)), 2)
                             if pairs[u][1] == pairs[v][0])
            best = max(best, chromatic(len(pairs), edge))
    return best


def test(n):
    triples = list(combinations(range(n), 3))
    gaps = set()
    for mask in range(1 << len(triples)):
        family = [t for i, t in enumerate(triples) if mask >> i & 1]
        s, k = shadows(n, family)
        u = shift_bound(n, family)
        edges = set()
        for i, j in combinations(range(len(family)), 2):
            (a, b, c), (p, q, r) = family[i], family[j]
            assert a <= p
            assert int(b == p) + int(c == p) <= 1
            if p in (b, c):
                edges.add((i, j))
        z = chromatic(len(family), frozenset(edges))
        assert z <= s <= 4**z
        assert u <= k <= 2**(1+2*u)
        assert k > 2 or s <= 2
        if s > k:
            gaps.add((s, k))
    print(n, "points", 1 << len(triples), "families", "strict gaps", sorted(gaps))


if __name__ == "__main__":
    for n in range(3, 6):
        test(n)
    example = [(0, 1, 3), (0, 2, 4), (1, 2, 3), (2, 3, 4)]
    assert shadows(5, example) == (4, 3)

"""Local eight-path lemma and two-hub example for SHARED-DETOURS.md."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import gcd


def graph(*paths):
    adj = {}
    for path in paths:
        for a, b in zip(path, path[1:]):
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
    return adj


def paths(adj, start, end, avoid=()):
    def visit(path):
        if path[-1] == end:
            yield path
        else:
            for v in adj[path[-1]]:
                if v not in path and v not in avoid:
                    yield from visit(path + (v,))

    return visit((start,))


def cycles(adj):
    for v, neighbors in adj.items():
        # The least vertex and the unordered pair of its cycle neighbors.
        for a, b in combinations(sorted(w for w in neighbors if w > v), 2):
            for path in paths(adj, a, b, set(w for w in adj if w <= v)):
                yield (v,) + path


def power(n):
    return n >= 4 and n & (n - 1) == 0


def distances(adj, start):
    dist = {start: 0}
    queue = [start]
    for x in queue:
        for v in adj[x]:
            if v not in dist:
                dist[v] = dist[x] + 1
                queue.append(v)
    return dist


def witnesses(stats):
    a = tuple(range(9))
    # On the second path only vertices at positions 1 through 7 may
    # agree with the first. Each unused label 8+i is private to step i.
    patterns = [{i: i+1 for i in range(1, 7) if m & (1 << (i-1))}
                for m in range(1, 64)]
    patterns += [{i: i+1, i+1: i} for i in range(1, 7)]
    for match in patterns:
        b = (0, *(match.get(i, 8+i) for i in range(1, 8)), 8)
        pair = graph(a, b)
        left = distances(pair, 0)
        right = distances(pair, 8)
        if left[8] < 7 or any(power(len(c)) for c in cycles(pair)):
            continue
        stats["pairs"] += 1
        # A shared vertex at step i on the geodesic has distance i
        # from 0 and 7-i from 8 in the union, hence at least these
        # distances in the pair. A new vertex at step i has label 15+i.
        options = [[15+i] + [v for v in pair if left[v] >= i and right[v] >= 7-i]
                   for i in range(1, 7)]
        for inner in product(*options):
            if len(set(inner)) < 6:
                continue
            arc = (0, *inner, 8)
            adj = graph(a, b, arc)
            if distances(adj, 0)[8] == 7 and not any(power(len(c)) for c in cycles(adj)):
                stats["witnesses"] += 1
                yield adj, arc


def classify(adj, arc, stats):
    @cache
    def routes(x, y):
        return tuple(paths(adj, x, y))

    exact = [set(p) for p in routes(0, 8) if len(p) == 9]
    geodesics = [p for p in routes(0, 8) if len(p) == 8]
    on_geodesic = set().union(*geodesics)
    pool = set(adj) - set(arc)
    for p in geodesics:
        for i, x in enumerate(p):
            for j, r in enumerate(p):
                if r in arc and (abs(i-j) <= 2 or
                                 (abs(i-j) == 3 and
                                  any(len(q) in (6, 8, 12) for q in routes(x, r)))):
                    pool.discard(x)
    if any(p.isdisjoint(pool) for p in exact):
        return

    def classify_hubs(hubs):
        @cache
        def clean(x, y):
            return tuple(p for p in routes(x, y) if hubs.isdisjoint(p[1:-1]))

        for x, y in combinations(sorted(hubs), 2):
            if any(power(len(a)+len(b)-2) for a in clean(x, y) if len(a) >= 3
                   for b in routes(x, y)):
                return "complementary"

        for x in hubs & on_geodesic:
            for r in arc:
                if any(len(a) == 4 and len(b) == 5 and b[-2] not in a
                       for a in clean(x, r) for b in clean(x, r)):
                    return "three and four"

        # The witness has at most 21 vertices, so these are all possible
        # powers of two for the gcd of distinct positive lengths.
        for x, y in product(hubs, repeat=2):
            if x == y:
                continue
            ds = {len(p)-1 for p in clean(x, y) if len(p) >= 3}
            if not any(gcd(a, b) in (1, 2, 4, 8, 16) for a, b in combinations(ds, 2)):
                continue
            if any(len(a)+len(b) == 8 and set(a).isdisjoint(b)
                   for a in clean(x, 0) for b in clean(y, 8)):
                return "shortening"

        raise AssertionError((adj, arc, hubs))

    for size in range(1, len(pool)+1):
        for choice in combinations(pool, size):
            hubs = set(choice)
            if all(not hubs.isdisjoint(p) for p in exact):
                stats[classify_hubs(hubs)] += 1


def local_lemma():
    stats = Counter()
    for adj, arc in witnesses(stats):
        classify(adj, arc, stats)
    print(stats)
    assert stats["pairs"] == 38 and stats["witnesses"] == 2743
    assert stats["complementary"] == 17436
    assert stats["three and four"] == 60 and stats["shortening"] == 16


def lengths(adj, start, end, avoid=()):
    return {len(p)-1 for p in paths(adj, start, end, avoid)}


def control():
    a = tuple(range(9))
    b = (0, 9, 3, 2, 10, 11, 12, 13, 8)
    c = (0, 1, 14, 15, 16, 17, 12, 13, 8)
    arc = (0, 9, 3, 4, 5, 6, 7, 8)
    adj = graph(a, b, c)
    hubs = {2, 15}
    assert sorted(map(len, cycles(adj))) == [5, 9, 11, 12, 14, 14, 15]
    assert min(lengths(adj, 0, 8)) == len(arc) - 1 == 7
    routes = [p for p in paths(adj, 0, 8) if len(p) == 9]
    assert set(routes) == {a, b, c}
    assert not set.intersection(*(set(p[1:-1]) for p in routes))
    assert all(hubs.intersection(p) for p in routes)
    links = lengths(adj, 2, 15)
    assert links == {3, 6, 11, 14, 15}
    assert not any(power(a + b) for a, b in product(links, repeat=2))
    assert [p for p in paths(adj, 0, 8, hubs)] == [arc]
    feet = {}
    for x in hubs:
        feet[x] = {(r, i) for i, v in enumerate(arc)
                   for r in lengths(adj, x, v, (hubs | set(arc)) - {x, v})}
    assert feet == {2: {(2, 0), (1, 2), (5, 7)}, 15: {(3, 0), (5, 7)}}
    print("Control checked. Hub links", sorted(links), "feet", feet)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    control()
    local_lemma()

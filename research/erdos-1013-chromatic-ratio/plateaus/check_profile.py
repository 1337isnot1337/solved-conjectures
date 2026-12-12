"""Exhaust the recolorings in PROFILE.md on the pentagon and its Mycielskian."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def partitions(adj, vertices, k):
    """Proper partitions into at most k classes, named in order of appearance."""
    f = {}
    order = sorted(vertices, key=lambda v: -len(adj[v]))

    def search(i, used):
        if i == len(order):
            yield dict(f)
            return
        v = order[i]
        blocked = {f[u] for u in adj[v] if u in f}
        for c in range(min(k, used + 1)):
            if c not in blocked:
                f[v] = c
                yield from search(i + 1, max(used, c + 1))
                del f[v]

    yield from search(0, 0)


def verify(n, edges, k):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(not (adj[u] & adj[v]) for u, v in edges)
    assert next(partitions(adj, range(n), k - 1), None) is None
    colors = set(range(k))
    count = trials = moments = 0

    @lru_cache(None)
    def chromatic(vertices):
        return next(s for s in range(k + 1)
                    if next(partitions(adj, vertices, s), None) is not None)

    for f in partitions(adj, range(n), k):
        count += 1
        options = [colors - {f[u] for u in adj[v]} for v in range(n)]
        minima = {1: 1, 2: 2, 3: 5}
        sums = {}
        for s in range(1, k + 1):
            for b in combinations(colors, s):
                external = sorted(colors.difference(b))
                total = 0
                for owners in product(b, repeat=len(external)):
                    trials += 1
                    remap = {c: a for c, a in zip(external, owners)}
                    chosen = {v: next((c for c in external
                                       if c in options[v] and remap[c] == f[v]), None)
                              for v in range(n) if f[v] in b}
                    g = {v: chosen.get(v, f[v]) for v in range(n)}
                    assert all(g[u] is None or g[u] != g[v] for u, v in edges)
                    residual = tuple(v for v, a in chosen.items() if a is None)
                    assert chromatic(residual) == s
                    total += len(residual)
                sums[frozenset(b)] = Fraction(total, s ** len(external))
        for r in range(2, k + 1):
            for a in combinations(colors, r):
                ds = [len(options[v]) for v in range(n) if f[v] in a]
                integral = 0
                for s in range(1, r):
                    moments += 1
                    z = Fraction(r * (s - 1), s * (r - 1))
                    expected = [sums[frozenset(b)] for b in combinations(a, s)]
                    actual = sum(expected) / len(expected)
                    upper = Fraction(s, r) * sum(z ** (d - 1) for d in ds)
                    assert minima[s] <= actual <= upper
                    integral += Fraction(r * r * minima[s],
                                         (r - 1) * s * s * (s + 1))
                assert sum(Fraction(1, d) for d in ds) >= integral
    print(n, "vertices,", count, "colorings,", trials, "assignments,", moments, "moments")
    return count


cycle = [(v, (v + 1) % 5) for v in range(5)]
assert verify(5, cycle, 3) == 5
lift = cycle + [(v, 5 + (v + t) % 5)
                for v in range(5) for t in (-1, 1)] + [(v + 5, 10) for v in range(5)]
assert verify(11, lift, 4) == 520

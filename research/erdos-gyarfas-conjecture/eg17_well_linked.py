"""Finite checks for EG17-WELL-LINKED.md. Requires NetworkX 3.7."""

from collections import Counter
from itertools import combinations
from math import gcd
from random import Random

import networkx as nx


def physical_minimum(g, starts, ends):
    """Enumerate all simultaneous choices, with no prescribed bijection."""
    costs = {frozenset(): 0}
    for s in starts:
        choices = []
        for t in ends:
            for path in nx.all_simple_paths(g, s, t):
                if (set(path[1:-1]) & (starts | ends)) == set():
                    choices.append(frozenset(path))
        costs = {
            used | path: old + len(path)
            for used, old in costs.items()
            for path in choices
            if not path & used
        }
    return min(costs.values(), default=None)


def check_tolls(g, starts, ends, cost, rng, checks):
    p = len(starts)
    q = rng.randint(1, 4)
    toll = {v: rng.randrange(3 * q + 1) for v in g}
    # Distances including the start, independently by repeated relaxation.
    d = {v: q + toll[v] if v in starts else 10**6 for v in g}
    for _ in g:
        for v in g:
            d[v] = min(d[v], min(d[u] for u in g[v]) + q + toll[v])
    target = min(d[v] for v in ends)
    assert p * target - sum(toll.values()) <= q * cost
    paid = 0
    for i in range(target):
        small = {v for v in g if d[v] <= i}
        cut = {v for v in g if d[v] - q - toll[v] <= i < d[v]}
        assert len(cut) >= p
        assert not set(nx.node_boundary(g, small)) - cut
        assert len(g) - len(small) >= len(cut)
        ordinary = {v for v in cut if d[v] - q <= i}
        assert ordinary == {v for v in g if i < d[v] <= i + q}
        paid += len(cut - ordinary)
        checks["frontier times"] += 1
    assert paid <= sum(toll.values())
    checks["linkages"] += 1


def linkage_tests(rng, checks):
    for g in nx.graph_atlas_g():
        if not 4 <= len(g) <= 6 or not nx.is_connected(g):
            continue
        for p in range(2, len(g) // 2 + 1):
            for s in combinations(g, p):
                for t in combinations(sorted(set(g) - set(s)), p):
                    if s >= t:
                        continue
                    starts, ends = set(s), set(t)
                    cost = physical_minimum(g, starts, ends)
                    if cost is not None:
                        check_tolls(g, starts, ends, cost, rng, checks)


def step_options(w, rng, mode):
    if mode == 0:
        a, b, c, d = (rng.randint(1, (w - 1) // 2) for _ in range(4))
        return sorted({a + c, b + d, a + 1 + d, b + 1 + c})
    if mode == 1:
        base = rng.randint(1, w - 2)
        return [base, base + rng.randint(1, 2)]
    while True:
        opt = sorted(set(rng.choices(range(1, w + 1), k=5)))
        if gcd(*(x - opt[0] for x in opt)) in (1, 2):
            return opt


def extend(s, k, a):
    """One choice in the window argument, with changes stored as bits."""
    possible = 0
    for x in a:
        possible |= s << x
    mask = (1 << (2 * k + 1)) - 1
    for x in a:
        updated = (possible >> x) & mask
        if updated != s:
            return updated, x
    return s, a[0]


def schedule(w, rng, checks):
    """Use a separate full sumset per arm to verify every actual closing cost."""
    k = 16 * w
    r = 2 * k
    power = 1 << (256 * w * w - 1).bit_length()
    length = [rng.randint(1, w) for _ in range(3)]
    window = [1 << k] * 3
    reachable = [1] * 3
    baseline = [0] * 3
    mode = rng.randrange(4)
    for j in range(1, r + 1):
        level = (j * power) // r
        for i in range(3):
            a = step_options(w, rng, mode if mode < 3 else rng.randrange(3))
            window[i], x = extend(window[i], k, a)
            new = 0
            for y in a:
                new |= reachable[i] << y
            reachable[i] = new
            baseline[i] += x
            length[i] += x
            fill = 0
            while length[i] < level:
                d = rng.randint(1, w)
                length[i] += d
                fill += d
            assert level <= length[i] <= level + w and fill <= 17 * w
            checks["adjustable visits"] += 1
    for i in range(3):
        length[i] += rng.randint(1, w)
        assert all((window[i] >> (k + x)) & 1 for x in range(-k, k + 1, 2))
    i, j = next(
        (i, j) for i, j in combinations(range(3), 2)
        if (length[i] + length[j]) % 2 == 0
    )
    need = baseline[i] + 2 * power - length[i] - length[j]
    assert need >= 0 and (reachable[i] >> need) & 1
    checks["three-path closures"] += 1


if __name__ == "__main__":
    checks = Counter()
    rng = Random(1706401)
    linkage_tests(rng, checks)
    for w in [5, 6, 7, 9, 12, 17, 23, 32]:
        for _ in range(24):
            schedule(w, rng, checks)
    print(dict(sorted(checks.items())))

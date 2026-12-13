#!/usr/bin/env python3
"""Audit the projection count, triple bounds and the subdivided K4 case."""
from itertools import combinations
from random import Random


def lengths(g, a, b, wanted):
    if a == b:
        return 0 in wanted

    def dfs(v, seen, d):
        if v == b:
            return d in wanted
        if d == max(wanted):
            return False
        return any(dfs(w, seen | {w}, d + 1) for w in g[v] - seen)
    return dfs(a, {a}, 0)


def check_ports(g, part, picked):
    other = set(range(len(g))) - part
    pairs = {tuple(sorted((a, b))) for a, b in combinations(sorted(picked), 2)
             if lengths(g, a, b, {4})}
    f, cert = {}, set()
    for r in part:
        groups = [g[l] & (picked - {r}) for l in g[r]]
        nonempty = [group for group in groups if group]
        assert all(not a & b for a, b in combinations(nonempty, 2))
        f[r] = len(nonempty)
        cert |= {tuple(sorted((u, v))) for a, b in combinations(nonempty, 2)
                 for u in a for v in b}
    assert cert == pairs
    h = sum(len(g[l]) == 3 and len(g[l] & picked) in (1, 2) for l in other)
    assert sum(f.values()) == 2 * len(picked) + h
    if len(pairs) <= 1:
        assert max(f.values()) <= 2
        assert sum(a == 2 for a in f.values()) <= (2 if pairs else 0)
        assert len(part) >= 2 * len(picked) + h - (2 if pairs else 0)
    return len(pairs), sum(a == 2 for a in f.values())


def check_triples():
    for n, expected in [(4, 1), (5, 2), (6, 4)]:
        triples = [set(x) for x in combinations(range(n), 3)]
        def search(i, selected):
            if i == len(triples):
                return len(selected)
            a = search(i + 1, selected)
            if all(len(t & triples[i]) <= 1 for t in selected):
                a = max(a, search(i + 1, selected + [triples[i]]))
            return a
        assert search(0, []) == expected
    graph = {i: set() for i in range(10)}
    pins = {}
    for z, (a, b) in enumerate(combinations(range(4), 2), 4):
        graph[a].add(z)
        graph[b].add(z)
        graph[z] |= {a, b}
        pins[a, b] = pins[b, a] = z
    route = [v for i in range(4) for v in (i, pins[i, (i + 1) % 4])]
    assert len(set(route)) == 8 and all(b in graph[a] for a, b in zip(route, route[1:] + route[:1]))


def main():
    rng = Random(2002)
    checked = under = two = 0
    for trial in range(220):
        n = rng.randrange(6, 13)
        g = [{(i + 1) % (2*n), (i - 1) % (2*n)} for i in range(2*n)]
        for _ in range(rng.randrange(1, 12)):
            a, b = 2*rng.randrange(n), 2*rng.randrange(n) + 1
            if b not in g[a] and len(g[a]) == len(g[b]) == 2 and not lengths(g, a, b, {3, 7}):
                g[a].add(b)
                g[b].add(a)
        for color in (0, 1):
            part = set(range(color, 2*n, 2))
            avail = sorted(i for i in part if len(g[i]) == 2)
            for _ in range(12):
                picked = set(rng.sample(avail, rng.randrange(min(5, len(avail)) + 1)))
                p, doubled = check_ports(g, part, picked)
                checked += 1
                under += int(p <= 1)
                two += int(p == 1 and doubled == 2)
    check_triples()
    assert checked and under
    print(f"{checked} physical port projections; {under} with at most one four-edge pair, "
          f"{two} attaining the two-center cap; triple packing bounds and physical C8 checked")


if __name__ == "__main__":
    main()

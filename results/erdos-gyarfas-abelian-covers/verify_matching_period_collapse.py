#!/usr/bin/env python3
"""Replay high-girth period collapse and the Hamiltonian chord-flip lemma."""
from math import gcd
from random import Random

def adjacent(a, b):
    n = len(a)
    adj = [set() for _ in range(2 * n)]
    for u in range(n):
        for v in (u, a[u], b[u]):
            adj[2*u].add(2*v+1)
            adj[2*v+1].add(2*u)
    assert all(len(x) == 3 for x in adj)
    return adj


def distances(adj, sources, limit, skip=None):
    d = {x: 0 for x in sources}
    q = list(sources)
    for u in q:
        if d[u] == limit:
            continue
        for v in adj[u]:
            if v not in d and (skip is None or {u, v} != skip):
                d[v] = d[u] + 1
                q.append(v)
    return d


def physical_girth_within(adj, cap):
    g = cap + 1
    for x in range(0, len(adj), 2):
        for y in adj[x]:
            d = distances(adj, [x], g-2, {x, y})
            if y in d:
                g = min(g, d[y] + 1)
    return g


def raw_period(a, b):
    n = len(a)
    out = [set(q) for q in zip(a, b)]
    back = [set() for _ in a]
    for x, ys in enumerate(out):
        for y in ys:
            back[y].add(x)
    d = distances(out, [0], n)
    assert len(d) == len(distances(back, [0], n)) == n
    g = 0
    for x, ys in enumerate(out):
        for y in ys:
            g = gcd(g, d[x] + 1 - d[y])
    return g


def switch_fixture(cap, h, w):
    n = h*w
    a = [(x+1) % n for x in range(n)]
    b = [(x+h+1) % n for x in range(n)]
    protect, swap = h-1, n-h-1
    b[protect], b[swap] = b[swap], b[protect]
    assert b[protect] == 0
    steps = 0
    adj = adjacent(a, b)
    for g in range(4, cap+1, 2):
        for x in range(n):
            if x == protect:
                continue
            y = b[x]
            d = distances(adj, [2*x], g-1, {2*x, 2*y+1})
            if 2*y+1 not in d:
                continue
            assert d[2*y+1] == g-1
            near = distances(adj, [2*x, 2*y+1], cap)
            z = next((z for z in range(x % h, n, h)
                      if z != protect and 2*z not in near and 2*b[z]+1 not in near), None)
            if z is None:  # fixture narrower than the proved safe bound
                return None
            other = b[z]
            for u, v in ((2*x, 2*y+1), (2*z, 2*other+1)):
                adj[u].remove(v)
                adj[v].remove(u)
            for u, v in ((2*x, 2*other+1), (2*z, 2*y+1)):
                adj[u].add(v)
                adj[v].add(u)
            b[x], b[z] = b[z], b[x]
            steps += 1
    assert adj == adjacent(a, b)
    assert physical_girth_within(adj, cap) > cap
    assert raw_period(a, b) == h
    matching = [x+1 if x < h-1 else 0 if x == h-1 else x for x in range(n)]
    inv = {y: x for x, y in enumerate(matching)}
    remaining = [tuple(inv[y] for y in (x, a[x], b[x]) if y != matching[x])
                 for x in range(n)]
    assert raw_period(*zip(*remaining)) == 1
    near = distances(adj, [0, 2*a[0]+1], cap)
    s = next((y for y in range(1, n, h)
              if gcd(n, y) == 1 and 2*y not in near and 2*a[y]+1 not in near), None)
    if s is None:
        return None
    a[0], a[s] = a[s], a[0]
    assert raw_period(a, b) == 1
    assert physical_girth_within(adjacent(a, b), cap) > cap
    return steps


def chord_flip_audit():
    rng = Random(641214)
    count = 0
    for n in range(3, 21):
        a = [(x+1) % n for x in range(n)]
        for shift in range(2, n):
            b = [(x+shift) % n for x in range(n)]
            x = rng.randrange(n)
            y = b[x]
            length = (x-y) % n+1
            c = [(y+i) % n for i in range(length)]
            assert c[-1] == x
            m = list(range(n))
            for u, v in zip(c, c[1:] + c[:1]):
                m[u] = v
            inv = {v:u for u,v in enumerate(m)}
            remaining = [tuple(inv[v] for v in (u, a[u], b[u]) if v != m[u])
                         for u in range(n)]
            g = raw_period(*zip(*remaining))
            assert gcd(length, n+1) % g == 0
            count += 1
    print(f"{count} Hamiltonian chord flips checked against the gcd bound")


def switch_audit():
    total, success, switch = 0, 0, 0
    for cap, w in ((4, 29), (6, 59), (8, 113)):
        matched = 0
        for h in (cap+1, cap+3, cap+5):
            total += 1
            n = switch_fixture(cap, h, w)
            if n is not None:
                matched += 1
                switch += n
        assert matched
        success += matched
    print(f"{success}/{total} narrow-fixture period collapses (matching flip and graph switch) for cutoffs 4, 6, 8, "
          f"after {switch} phase-preserving short-cycle repairs")



if __name__ == "__main__":
    switch_audit()
    chord_flip_audit()

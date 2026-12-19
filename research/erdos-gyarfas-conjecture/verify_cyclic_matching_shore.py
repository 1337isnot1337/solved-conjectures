#!/usr/bin/env python3
"""Exact physical replay of period, seam deficits and disjoint folded cycles."""
from math import gcd
from random import Random

from verify_repeated_strip_cycles import height, variable_witness


def sample(w, h, seed, mode):
    rng = Random(seed)
    widths = [w] * h
    a = [[x for x in range(w)] for _ in range(h)]
    a[-1] = [(x + 1) % w for x in range(w)]  # one spanning directed cycle
    b = []
    for j in range(h):
        shift = rng.randrange(1, w) if j < h - 1 else 0
        b.append({x: (x + shift) % w for x in range(w)})
    if mode == "gaps":
        for j in range(h - 1):
            if rng.randrange(9) == 0:
                del b[j][rng.randrange(w)]
    if mode == "unequal":
        for j in range(1, h - 1, 3):
            if rng.randrange(4) == 0:
                widths[j] += 1
                b[j-1][0] = w
                b[j][w] = b[j].pop(0)
    return widths, [set(enumerate(a[j])) | set(b[j].items()) for j in range(h)]


def period(widths, seams):
    h = len(seams)
    out, back = {}, {}
    for i, w in enumerate(widths):
        for x in range(w):
            out[i, x] = []
            back[i, x] = []
    for i, e in enumerate(seams):
        for x, y in e:
            u, v = (i, x), ((i + 1) % h, y)
            out[u].append(v)
            back[v].append(u)
    def traverse(adj):
        d = {(0, 0): 0}
        stack = [(0, 0)]
        for u in stack:
            for v in adj[u]:
                if v not in d:
                    d[v] = d[u] + 1
                    stack.append(v)
        return d
    d = traverse(out)
    assert len(d) == len(out) == len(traverse(back))
    g = 0
    for u, vs in out.items():
        for v in vs:
            g = gcd(g, d[u] + 1 - d[v])
    return g


def split_seam(w, edges):
    left, right = [set() for _ in range(w)], [set() for _ in range(w)]
    for x, y in edges:
        left[x].add(y)
        right[y].add(x)
    assert all(len(a) == 2 for a in left + right)
    a = {}
    for root in range(w):
        if root in a:
            continue
        x, y = root, min(left[root])
        while x not in a:
            a[x] = y
            x = next(iter(right[y] - {x}))
            y = next(iter(left[x] - {y}))
        assert x == root and y == a[root]
    b = {x: next(iter(left[x] - {a[x]})) for x in a}
    assert len(set(a.values())) == len(set(b.values())) == w
    return a, b


def extract(widths, seams, s, levels, used):
    w, h = widths[s % len(widths)], len(widths)
    rows = [list(range(w))]
    ds = []
    for i in range(s, s + levels):
        a, b = split_seam(w, seams[i % h])
        prev = rows[-1]
        after = [a[x] for x in prev]
        ix = {x: j for j, x in enumerate(after)}
        ds.append([ix[b[x]] for x in prev])
        rows.append(after)
    ledger = dict(square=0, restrict=0, full=0)
    z = variable_witness(ds, list(range(w)), 0, ledger)
    assert all(i != 0 or c == 0 for i, c, _ in z)
    assert all(i != levels or c == 1 for i, c, _ in z)
    z = [((s + i) % h, c, rows[i][x]) for i, c, x in z]
    assert len(z) == len(set(z)) and len(z) & (len(z) - 1) == 0
    assert not set(z) & used
    used.update(z)
    for x, y in zip(z, z[1:] + z[:1]):
        if x[1] == 1:
            x, y = y, x
        i, c, u = x
        j, k, v = y
        assert (c, k) == (0, 1)
        assert (i == j and u == v) or (j == (i + 1) % h and (u, v) in seams[i])
    return s % h + levels >= h


def audit(w, h, seed, mode):
    widths, seams = sample(w, h, seed, mode)
    assert period(widths, seams) == h
    bad, deficits = [], []
    for j in range(h):
        left, right = widths[j], widths[(j + 1) % h]
        e = len(seams[j])
        d = 2 * (left + right - e)
        assert d >= 2 * abs(left - right)
        if d:
            bad.append(j)
        deficits.append(d)
    r = sum(deficits)
    assert len(bad) <= r // 2 and max(widths) - min(widths) <= r // 4
    n, fold, used, p = sum(widths), 0, set(), 0
    if not bad:
        windows = [(s, height(w)) for s in range(0, h - height(w) + 1, height(w))]
    else:
        windows = []
        for left, right in zip(bad, bad[1:] + [bad[0] + h]):
            width = widths[(left + 1) % h]
            f = height(width)
            assert all(widths[x % h] == width for x in range(left + 1, right + 1))
            windows.extend((s, f) for s in range(left + 1, right - f + 1, f))
        for t in range(1, max(widths) + 3):
            assert h <= height(t) * (len(bad) + len(windows)) + (n - h) // t
    for s, f in windows:
        fold += extract(widths, seams, s, f, used)
        p += 1
    return p, fold, len(bad), len(set(widths)) > 1


def cube_periods():
    # The deleted diagonal of the bipartite crown is independent of M.
    observed = []
    for m in ((1, 0, 3, 2), (1, 2, 3, 0)):
        edges = {(i, j) for i in range(4) for j in range(4) if i != j and i != m[j]}
        observed.append(period([4], [edges]))
    assert observed == [2, 1]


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


def main():
    ns = 0
    keys = [0, 0, 0, 0]
    for w in range(3, 8):
        f = height(w)
        for h in (f, f + 1, 2 * f, 3 * f + 5):
            for mode in ("ring", "gaps", "unequal"):
                for seed in range(4):
                    q = audit(w, h, seed, mode)
                    keys = [x + y for x, y in zip(keys, q)]
                    ns += 1
    cube_periods()
    assert all(keys)
    print(f"{ns} periodic shores: {keys[0]} disjoint cycles, {keys[1]} folded windows, "
          f"{keys[2]} defective seams, {keys[3]} variable-width shores; cube periods 2 and 1")


if __name__ == "__main__":
    main()
    switch_audit()
    chord_flip_audit()

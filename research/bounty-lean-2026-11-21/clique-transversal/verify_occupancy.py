"""Finite checks for OCCUPANCY.md. Run with Python 3, no extra packages."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def join(g, x, y):
    assert x != y and y not in g[x]
    g[x].add(y)
    g[y].add(x)


def add(g, n):
    old = len(g)
    g.extend(set() for _ in range(n))
    return list(range(old, old + n))


def link(g, x, y):
    for u, v in product(x, y):
        join(g, u, v)


def cone(g, edges):
    c = add(g, 2)
    a = [add(g, 2) for _ in range(3)]
    link(g, c, sum(a, []))
    for j in (0, 2):
        link(g, a[1], a[j])
        if j in edges:
            link(g, add(g, 2), a[1] + a[j])
    return c, a


def check_cones():
    cases = 0
    for edges in [(), (0,), (2,), (0, 2)]:
        g = []
        c, a = cone(g, edges)
        triples = [(i, j, k) for i in range(len(g))
                   for j in g[i] if i < j for k in g[i] & g[j] if j < k]
        polys = [[0, 0, 0] for _ in range(len(g) + 1)]
        for bits in product((0, 1), repeat=len(g)):
            cases += 1
            if any(bits[i] and bits[j] and bits[k] for i, j, k in triples):
                continue
            row = polys[sum(bits)]
            row[0] += 1
            row[1] += bits[c[0]]
            row[2] += sum(bits[j] for j in g[c[0]])
        for z in [F(1, 3), F(1), F(4)]:
            direct = [sum(row[j]*z**i for i, row in enumerate(polys))
                      for j in range(3)]
            x = (1+z)**2 - 1
            predicted = [0, 0, 0]
            for s in product((0, 1), repeat=len(a)):
                e = s[1]*sum(s[j] for j in edges)
                allowed = not s[1] or not (s[0] or s[2])
                w = x**sum(s) * (1+z)**(2*(len(edges)-e))
                total = w*((1+z)**2 if allowed else 1)
                predicted[0] += total
                predicted[1] += w*z*(1+z)*allowed
                predicted[2] += total*sum(s)*2*z*(1+z)/x
            assert predicted == direct
    print("cone subsets", cases, "partition and moment triples", 12)


def check_hubs():
    # For a=1, sum the exact 4 hub and 4 bag-support bits.
    ring = [(i, (i+1) % 4) for i in range(4)]
    rows = [(0, 2), (1, 3)]
    masks = list(product((0, 1), repeat=4))
    for z, independent, blocked in product([F(1, 3), F(1), F(4)], (0, 1), range(4)):
        weights = {}
        for h in masks:
            if any(h[i]*h[j] and (independent or blocked >> r & 1)
                   for r, (i, j) in enumerate(rows)):
                continue
            def ok(b):
                if independent:
                    return all(not (b[i]*b[j] or h[i]*(b[i]+b[j])) for i, j in ring)
                return all(not h[i]*b[i]*b[j] for i, j in ring)
            weights[h] = z**sum(h)*sum(((1+z)**7-1)**sum(b) for b in masks if ok(b))
        total = sum(weights.values())
        for i in range(4):
            assert sum(w*h[i] for h, w in weights.items()) <= total*2*z/(1+z)**4
            assert sum(w*h[i]*h[(i+2) % 4] for h, w in weights.items()) <= total*2*z*z/(1+z)**5
    print("hub tests", 3*2*4*4*2)


def check_graph():
    # D=48. Use a pair of finite cones and the book adjustment.
    a = 3
    g, groups = [], []
    for edges in [(0, 2), ()]:
        start = len(g)
        c, bags = cone(g, edges)
        groups.extend([c, *bags])
        for i in range(start+8, len(g), 2):
            groups.append([i, i+1])
    count = sum(map(len, g))//2
    k = next(j for j in range(1, 5) if (count+3*j) % 4 == 0)
    last = next(j for j in range(1, 4*a, 2)
                if (count+3*(k-1)+2*j+1) % (8*a) == 0)
    for size in [1]*(k-1) + [last]:
        x, y = add(g, 2)
        join(g, x, y)
        pages = add(g, size)
        link(g, [x, y], pages)
        groups.extend([[x], [y]])
        groups.extend(pages[i:i+a] for i in range(0, size, a))
    need = [(16*a-len(nb))//2 for nb in g]
    rows = []
    for group in groups:
        for part in range(4):
            bag = [add(g, 7*a) for _ in range(4)]
            hub = [add(g, a) for _ in range(4)]
            for i in range(4):
                link(g, bag[i], bag[(i+1) % 4])
                link(g, hub[i], bag[i]+bag[(i+1) % 4])
            for j, (x, y) in enumerate(zip(hub[0]+hub[1], hub[2]+hub[3])):
                join(g, x, y)
                old = [v for v in group if need[v] > 2*a*part+j]
                rows.append(([x, y], old))
    slots = sum(2*a-1-len(old) for _, old in rows)
    assert slots % (8*a) == 0
    dummy = add(g, slots//(8*a))
    pos = 0
    for pair, old in rows:
        free = 2*a-1-len(old)
        link(g, pair, old+[dummy[(pos+i) % len(dummy)] for i in range(free)])
        pos += free
    seen, stack = {0}, [0]
    while stack:
        for v in g[stack.pop()] - seen:
            stack.append(v)
            seen.add(v)
    assert len(seen) == len(g)
    for i, nb in enumerate(g):
        assert len(nb) == 16*a
        for j in nb:
            if j > i:
                common = nb & g[j]
                assert common and all(common.isdisjoint(g[k]) for k in common)
    print("connected regular example", len(g), "vertices", len(g)*8*a, "edges")


if __name__ == "__main__":
    check_cones()
    check_hubs()
    check_graph()

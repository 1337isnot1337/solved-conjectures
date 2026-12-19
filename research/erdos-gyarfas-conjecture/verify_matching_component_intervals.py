#!/usr/bin/env python3
"""Replay exact component-interval budgets and two-seam constraints."""

from collections import Counter
from itertools import combinations, permutations
from random import Random

from verify_acyclic_exterior_prefix import EXPECTED, census, independent_audit


def edge(a, b):
    return tuple(sorted((a, b)))


def physical(w):
    g = [set() for _ in range(2 * len(w))]
    for i, pred in enumerate(w):
        for a, b in [(2 * i, 2 * i + 1)] + [(2 * j + 1, 2 * i) for j in pred]:
            g[a].add(b)
            g[b].add(a)
    return g


def paths(g, a, b):
    out = {}

    def visit(path, seen):
        v = path[-1]
        d = len(path) - 1
        if v == b:
            out.setdefault(d, path)
            return
        if d == 14:
            return
        for u in sorted(g[v] - seen):
            visit(path + (u,), seen | {u})

    visit((a,), {a})
    return out


def seam_check(cap):
    hist, w = census(cap, len(EXPECTED[cap]) - 1)
    assert hist == EXPECTED[cap] and hist[-2:] == [1, 0]
    independent_audit(w, cap)
    formula = [tuple(sorted(([i - 1] if i else [])
                            + ([i - 3] if i >= 3 and i % 3 != 2 else [])))
               for i in range(len(w))]
    assert list(w) == formula
    g = physical(w)
    L = {i: 3 - len(g[i]) for i in range(1, len(g), 2) if len(g[i]) < 3}
    R = {i: 3 - len(g[i]) for i in range(0, len(g), 2) if len(g[i]) < 3}
    assert sum(L.values()) == sum(R.values()) == cap
    tables = {(u, v): paths(g, u, v) for ports in [L, R] for u in ports for v in ports}
    n = len(g)
    for ports in (L, R):
        assert sorted(ports.values()) == [1] * (cap - 2) + [2]
        assert all({10, 14} <= tables[u, v].keys() for u, v in combinations(ports, 2))

    def pair(a, b):
        u, v = a
        x, y = b
        left, right = tables[u, x], tables[y, v]
        clash = None
        for d in left:
            for h in right:
                r = d + h + 2
                if r in (4, 8, 16) and (clash is None or r < clash):
                    p = left[d] + tuple(i + n for i in right[h])
                    assert len(set(p)) == len(p) == r
                    seam = {edge(u, v + n), edge(x, y + n)}
                    es = {edge(i, j) for i, nbr in enumerate(g) for j in nbr}
                    es |= {edge(i + n, j + n) for i, j in list(es)}
                    assert all(edge(i, j) in es | seam for i, j in zip(p, p[1:] + p[:1]))
                    clash = r
        return clash

    candidates = list((u, v) for u in L for v in R)
    collisions = {frozenset((a, b)): pair(a, b) for a, b in combinations(candidates, 2)}

    def capacities(edges):
        cl, cr = Counter(u for u, v in edges), Counter(v for u, v in edges)
        return all(k <= L[u] for u, k in cl.items()) and all(k <= R[v] for v, k in cr.items())

    forbidden = 3 if cap == 6 else 4
    counts = []
    for k in range(forbidden + 1):
        possible = 0
        for edges in combinations(candidates, k):
            if capacities(edges) and not any(collisions[frozenset(p)] for p in combinations(edges, 2)):
                possible += 1
        counts.append(possible)
    assert counts == ([1, 25, 4, 0] if cap == 6 else [1, 36, 50, 4, 0])
    # Independent enumeration of full capacity patterns by permutations of slots.
    outs = [u for u, d in L.items() for _ in range(d)]
    ins = [v for v, d in R.items() for _ in range(d)]
    joins = {tuple(sorted(zip(outs, p))) for p in permutations(ins)}
    distribution = Counter()
    for j in joins:
        if len(set(j)) != len(j):
            continue
        assert capacities(j)
        conflicts = [collisions[frozenset(a)] for a in combinations(j, 2)]
        distribution[min(x for x in conflicts if x is not None)] += 1
    assert distribution == ({4: 64, 8: 104} if cap == 6 else {4: 330, 8: 862, 16: 8})
    print(f"Budget {cap}, {len(w)} blocks: sparse seams {counts}; "
          f"full two-seam witnesses {dict(sorted(distribution.items()))}")


def components(ids, match, edges, rng):
    # ids label left vertices; match[i] is the paired right vertex.
    inverse = {match[i]: i for i in ids}
    adj = {i: set() for i in ids}
    for i, j in edges:
        if i in ids and j in inverse and j != match[i]:
            adj[i].add(inverse[j])

    def reachable(s):
        found = {s}
        q = [s]
        for v in q:
            for u in adj[v] - found:
                found.add(u)
                q.append(u)
        return found

    reaches = {i: reachable(i) for i in ids}
    rest = set(ids)
    packets = []
    while rest:
        v = min(rest)
        group = {u for u in reaches[v] if v in reaches[u]}
        packets.append(group)
        rest -= group
    done = set()
    order = []
    while packets:
        available = [s for s in packets if not any(
            v not in done and v not in s and adj[v] & s for v in ids)]
        c = rng.choice(available)
        done |= c
        order.append(c)
        packets.remove(c)
    return order


def cubic_shore_test():
    rng = Random(64)
    checked = saturated = rematched = 0
    for _ in range(550):
        n = rng.randrange(6, 12)
        base = list(range(n))
        choices = [base[:]]
        for k in range(2):
            while True:
                p = base[:]
                rng.shuffle(p)
                if all(all(p[i] != q[i] for q in choices) for i in base):
                    choices.append(p)
                    break
        es = {(i, q[i]) for q in choices for i in base}
        ids = set(rng.sample(base, rng.randrange(1, n)))
        other = choices[1]
        if _ % 2:
            orbit = {0}
            u = other[0]
            while u:
                orbit.add(u)
                u = other[u]
            ids |= orbit
        alt = [other[i] if _ % 2 and i in orbit else i for i in base]
        order = components(ids, base, es, rng)
        order2 = components(ids, alt, es, rng)
        shape = lambda seq, m: {(frozenset(c), frozenset(m[i] for i in c)) for c in seq}
        assert shape(order, base) == shape(order2, alt)
        rematched += int(base != alt)

        def side(l, r):
            return sum(v in r and u not in l for u, v in es), sum(u in l and v not in r for u, v in es)

        B, Bl = side(ids, ids)
        assert B == Bl
        for a in range(len(order)):
            for b in range(a + 1, len(order) + 1):
                P = set().union(*order[:a])
                U = set().union(*order[a:b])
                S = set().union(*order[b:])
                ePS = sum(u in P and v in S for u, v in es)
                eSP = sum(u in S and v in P for u, v in es)
                assert eSP == 0
                bb, ll = side(U, U)
                RpU = sum(u not in ids and v in P | U for u, v in es)
                LP = sum(u in P and v not in ids for u, v in es)
                RS = sum(u not in ids and v in S for u, v in es)
                assert bb == ll == RpU - LP - ePS <= B
                assert (bb == B) == (RS == LP == ePS == 0)
                checked += 1
                saturated += int(bb == B)
    assert checked and saturated and rematched
    print(f"{checked} physical shore intervals, {saturated} saturated; "
          f"{rematched} matching flips with identical component vertex sets")


def small_component_ports():
    # The three analytic strongly connected shapes at five blocks.
    shapes = [
        [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
        [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)],
        [(0, 1), (0, 2), (2, 3), (3, 1), (1, 4), (4, 0)],
    ]
    for arcs in shapes:
        preds = [tuple(u for u, v in arcs if v == i) for i in range(5)]
        g = physical(preds)
        counts = []
        for side in (0, 1):
            points = [i for i in range(side, 10, 2) if len(g[i]) == 2]
            hits = [paths(g, u, v)[4] for u, v in combinations(points, 2)
                    if 4 in paths(g, u, v)]
            for p in hits:
                assert len(set(p)) == len(p) == 5
                assert all(v in g[u] for u, v in zip(p, p[1:]))
            assert len(hits) >= 2
            counts.append(len(hits))
        assert counts == [5, 5]
    print("Three strongly connected five-block shapes: five length-four port pairs per color")


if __name__ == "__main__":
    cubic_shore_test()
    small_component_ports()
    seam_check(6)
    seam_check(7)

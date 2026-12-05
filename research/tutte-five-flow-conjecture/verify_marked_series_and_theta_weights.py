"""Check the all-rank expansion and compute the two leading residues from subgraphs."""

from collections import Counter
from itertools import combinations, product

from verify_restoration_cycle_gram import cycles, forest_weight
from verify_three_current_restoration import PHASE
from verify_two_site_dipole_correlations import flows
from verify_two_subdivision_signing_sectors import insert, prism


def core_weight(n, edges, core):
    """Evaluate T(K/core;0,1) by signed forest enumeration, allowing parallel edges."""
    labels = list(range(n))
    for i in core:
        u, v = edges[i]
        a, b = labels[u], labels[v]
        labels = [a if x == b else x for x in labels]
    rank = len(set(labels)) - 1
    remaining = [(labels[u], labels[v]) for u, v in edges if labels[u] != labels[v]]
    weight = 0
    for size in range(rank + 1):
        for forest in combinations(remaining, size):
            roots = list(range(n))
            for u, v in forest:
                a, b = roots[u], roots[v]
                if a == b:
                    break
                roots = [a if x == b else x for x in roots]
            else:
                weight += (-1) ** (rank - size)
    return weight


def fundamental_cycles(n, edges, core):
    forest = [[] for _ in range(n)]
    basis = []
    for i in sorted(core):
        tail, head = edges[i]
        previous = {head: None}
        order = [head]
        for v in order:
            for w, edge, sign in forest[v]:
                if w not in previous:
                    previous[w] = (v, edge, sign)
                    order.append(w)
        if tail not in previous:
            forest[tail].append((head, i, 1))
            forest[head].append((tail, i, -1))
            continue
        row = [0] * len(edges)
        row[i] = 1
        v = tail
        while v != head:
            v, edge, sign = previous[v]
            row[edge] = sign
        basis.append(row)
    return basis


def check_all_ranks(n, edges):
    b = len(edges) - n + 1
    triples = [(f, g, h) for f in range(len(edges)) for g, h in combinations(range(len(edges)), 2)
               if f != g and f != h]
    totals = {marks: [0, 0] for marks in triples}
    rooted = {(f, g, v): 0 for f in range(len(edges)) for g in range(len(edges))
              if set(edges[f]).isdisjoint(edges[g]) for v in edges[g]}
    for mask in range(1, 1 << len(edges)):
        core = {i for i in range(len(edges)) if mask >> i & 1}
        basis = fundamental_cycles(n, edges, core)
        vectors = {i: tuple(row[i] for row in basis) for i in core}
        if any(not any(v) for v in vectors.values()):
            continue
        r = len(basis)
        weight = (-1) ** (b - r) * core_weight(n, edges, core)
        for f, g, v in rooted:
            if f not in core or g not in core:
                continue
            others = [i for i in core if i != g and v in edges[i]]
            if len(others) != 2:
                continue
            vf = vectors[f]
            parallel = {vf, tuple(-q for q in vf)}
            if vectors[g] in parallel:
                continue
            if any(vectors[i] in parallel for i in others):
                rooted[f, g, v] += weight * 5 ** (r-2)
        for marks in triples:
            if not core.issuperset(marks):
                continue
            a, d, e = (vectors[i] for i in marks)
            ratios = [(s, t) for s, t in product((-1, 1), repeat=2)
                      if all(y == s*x and z == t*x for x, y, z in zip(a, d, e))]
            if ratios:
                s, t = ratios[0]
                totals[marks][0] += weight * 5 ** (r-1) * s * t
                continue
            cuts = [(s, t) for s, t in product((-1, 1), repeat=2)
                    if all(x+s*y+t*z == 0 for x, y, z in zip(a, d, e))]
            if cuts:
                s, t = cuts[0]
                totals[marks][1] += weight * 5 ** (r-2) * s * t
    native = [x for x, _ in flows(n, edges, [0]*n)]
    for (f, g, h), (a, d) in totals.items():
        moment = sum(PHASE[x[f]]**2 * PHASE[x[g]] * PHASE[x[h]] for x in native)
        assert moment == 4*(a-(1+2j)*d)
    for (f, g, v), count in rooted.items():
        divergence = 0
        for h, (tail, head) in enumerate(edges):
            if h in (f, g):
                continue
            key = (f, min(g, h), max(g, h))
            divergence += totals[key][1] * ((v == tail) - (v == head))
        assert divergence == count * (1 if edges[g][0] == v else -1)
    return len(triples)


def theta_arms(edges, support):
    adj = {}
    for i in support:
        u, v = edges[i]
        adj.setdefault(u, []).append((v, i, 1))
        adj.setdefault(v, []).append((u, i, -1))
    branch = [v for v, items in adj.items() if len(items) == 3]
    if len(branch) != 2 or any(len(items) not in (2, 3) for items in adj.values()):
        return None
    start, end = branch
    arms = []
    for w, i, sign in adj[start]:
        arm = {i: sign}
        while w not in branch:
            w, i, sign = next(item for item in adj[w] if item[1] != i)
            arm[i] = sign
        if w != end:
            return None
        arms.append(arm)
    return arms


def check_pair():
    edges = [(0,6),(1,7),(2,7),(1,8),(2,8),(3,8),(1,9),(2,9),(4,9),
             (0,10),(5,10),(7,10),(0,11),(3,11),(4,11),(3,12),(5,12),
             (6,12),(4,13),(5,13),(6,13)]
    n, f, g = 14, 1, 12
    b = len(edges)-n+1
    all_cycles = [dict(c) for c in cycles(n, edges)]
    supports = {frozenset(c) | frozenset(d) for c, d in combinations(all_cycles, 2)
                if c.keys() & d.keys()}
    native = [x for x, _ in flows(n, edges, [0]*n)]
    assert len(native) == 1440
    pair = Counter((x[f], x[g]) for x in native)
    assert len(pair) == 16 and set(pair.values()) == {90}
    roots = []
    for f, g in ((f, g), (g, f)):
        W = [0]*len(edges)
        for core in supports:
            if f not in core or g not in core:
                continue
            arms = theta_arms(edges, core)
            if not arms or any(f in arm and g in arm for arm in arms):
                continue
            weight = forest_weight(n, edges, [(i, 1) for i in core])
            sign = next(arm[g] for arm in arms if g in arm)
            third = next(arm for arm in arms if f not in arm and g not in arm)
            for h, orient in third.items():
                W[h] += sign * orient * weight
        for h in range(len(edges)):
            moment = sum(PHASE[x[f]]**2 * PHASE[x[g]] * PHASE[x[h]] for x in native)
            assert (int(moment.real)+2*int(moment.imag)) % 5 == 0
            assert (8*(-1)**(b-2)*W[h]+int(moment.imag)) % 5 == 0
        tail, head = edges[g]
        counts = tuple(s * sum(w*((u == v)-(z == v)) for w, (u,z) in zip(W,edges))
                       for v, s in ((tail, 1), (head, -1)))
        assert all(value > 0 for value in counts) and any(value % 5 for value in counts)
        roots.append(counts)
    aug = insert(n, edges, f, g)
    assert sum(1 for _ in flows(n+2, aug, [0]*(n+2))) == 3600
    return roots


if __name__ == '__main__':
    for n, graph in ((4, list(combinations(range(4), 2))), (6, prism(3))):
        print(f'{check_all_ranks(n, graph)} exact marked triples on {n} vertices')
    print('Fourteen-site graph, rooted theta weights in the two orders:', check_pair())

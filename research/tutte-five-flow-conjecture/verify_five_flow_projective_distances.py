"""Compare projective distance and three-ratio corrections with physical flows."""

from collections import Counter
from itertools import combinations, product

from verify_six_flow_matching_repair import circulation_basis, circulate


def projective_rows(n, edges):
    basis = circulation_basis(edges, n)
    columns = list(zip(*basis))
    for x in product(range(5), repeat=len(basis)):
        if next((a for a in x if a), 0) == 1:
            yield tuple(y % 5 for y in circulate(columns, x))


def stars(n, edges):
    at = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        at[u].append((i, 1))
        at[v].append((i, -1))
    return at


def reachable(adjacency, root):
    seen = {root}
    stack = [root]
    while stack:
        for other in adjacency[stack.pop()]:
            if other not in seen:
                stack.append(other)
                seen.add(other)
    return seen


def chain_system(at, f, hole):
    ordinary = {i for i, x in enumerate(f) if x}
    path_edges = {i: set() for i in ordinary}
    triples = []
    for site in at:
        if any(i == hole for i, _ in site):
            continue
        outward = [(i, sign * f[i] % 5) for i, sign in site]
        z = next(i for i, a in outward if sum(b == a for _, b in outward) == 1)
        x, y = [i for i, _ in site if i != z]
        triples.append((x, y, z))
        path_edges[x].add(y)
        path_edges[y].add(x)
    owner = {}
    for i in sorted(ordinary):
        if i not in owner:
            owner.update({j: i for j in reachable(path_edges, i)})
    chains = set(owner.values())
    arcs = [(owner[z], owner[x]) for x, _, z in triples]
    forward = {a: {b for c, b in arcs if c == a} for a in chains}
    reach = {a: reachable(forward, a) for a in chains}
    component = {a: min(b for b in reach[a] if a in reach[b]) for a in chains}
    excess = Counter()
    for a, b in arcs:
        excess[component[a]] += 1
        excess[component[b]] -= 1
    return triples, owner, arcs, sum(max(0, x) for x in excess.values())


def parity_repairs(at, f, hole, system):
    triples, owner, arcs, _ = system
    chains = sorted(set(owner.values()))
    ends = [site for site in at if any(i == hole for i, _ in site)]
    for flags in product((False, True), repeat=len(chains)):
        active = dict(zip(chains, flags))
        if any(active[a] and not active[b] for a, b in arcs):
            continue
        signed = {i: [] for i in owner if active[owner[i]]}
        for x, y, z in triples:
            if x not in signed:
                continue
            constraints = [(x, y, 1), (x, z, 1)] if z in signed else [(x, y, -1)]
            for j, k, ratio in constraints:
                signed[j].append((k, ratio))
                signed[k].append((j, ratio))
        phase = {}
        root_of = {}
        consistent = True
        for root in signed:
            if root in phase:
                continue
            phase[root] = 1
            root_of[root] = root
            stack = [root]
            while stack:
                i = stack.pop()
                for j, r in signed[i]:
                    value = phase[i] * r
                    if j in phase:
                        consistent &= phase[j] == value
                    else:
                        phase[j] = value
                        root_of[j] = root
                        stack.append(j)
        if not consistent:
            continue
        marked = sorted({root_of[i] for site in ends for i, _ in site if i in signed})
        for choices in product((-1, 1), repeat=len(marked)):
            signs = dict(zip(marked, choices))
            sums = [sum(s * f[i] * phase[i] * signs[root_of[i]]
                        for i, s in site if i in signed) % 5 for site in ends]
            if sums[0] and sum(sums) % 5 == 0:
                return True
    return False


def distance_check(n, edges, p):
    at = stars(n, edges)
    pairs = [[i for i, _ in site[:2]] for site in at]
    rows = [(f, sum(1 << i for i, x in enumerate(f) if not x))
            for f in projective_rows(n, edges)]
    checks = 0
    for (f, a), (g, b) in combinations(rows, 2):
        if not a & b:
            t = sum((f[x]*g[y] - f[y]*g[x]) % 5 != 0 for x, y in pairs)
            assert t >= min(p, (n + 5) // 4)
            checks += 1
    return checks


def check_private(n, edges, f, hole, rows):
    at = stars(n, edges)
    system = chain_system(at, f, hole)
    ratios = Counter()
    repairs = 0
    for g in rows:
        if g[hole]:
            used = {b * pow(a, -1, 5) % 5 for a, b in zip(f, g) if a}
            ratios[len(used)] += 1
            if len(used) <= 3:
                t = sum((f[i]*g[j] - g[i]*f[j]) % 5 != 0
                        for (i, _), (j, _), _ in at)
                assert t <= system[-1] + 2
                repairs += 1
    assert bool(repairs) == parity_repairs(at, f, hole, system)
    return system[-1], ratios


def marked_cube():
    base = dict(zip(combinations(range(4), 2), (2, 1, 2, 1, 1, 2)))
    edges, first, second = [], [], []
    for u in range(4):
        for v in range(4):
            if u == v:
                continue
            pair = tuple(sorted((u, v)))
            x = base[pair] if u < v else -base[pair]
            y = -2 if pair in ((0, 2), (1, 3)) else 1
            middle = {(0, 3): 8, (2, 1): 9}.get((u, v))
            paths = [(u, v+4)] if middle is None else [(u, middle), (middle, v+4)]
            for edge in paths:
                edges.append(edge)
                first.append(x % 5)
                second.append(y % 5)
    edges.append((8, 9))
    return edges, first + [0], second + [0]


if __name__ == "__main__":
    small = [(4, list(combinations(range(4), 2)), 100),
             (6, [(a, b) for a in range(3) for b in range(3, 6)], 100),
             (8, [(v, v ^ k) for v in range(8) for k in (1, 2, 4) if v < v ^ k], 4)]
    print("Independent projective pairs:", sum(distance_check(*entry) for entry in small))
    n, edges, _ = small[1]
    rows = list(projective_rows(n, edges))
    outcomes = Counter()
    for f in rows:
        if f.count(0) == 1:
            _, sizes = check_private(n, edges, f, f.index(0), rows)
            outcomes[bool(sum(sizes[k] for k in range(4)))] += 1
    print("Three-ratio outcomes on private rows of K3,3:", dict(outcomes))
    edges, first, second = marked_cube()
    rows = list(projective_rows(10, edges))
    for f in (first, second):
        assert all(sum(sign * f[i] for i, sign in site) % 5 == 0 for site in stars(10, edges))
    b, sizes = check_private(10, edges, first, len(edges) - 1, rows)
    assert b == 0 and min(sizes) == 4
    b2, sizes2 = check_private(10, edges, second, len(edges) - 1, rows)
    assert min(sizes2) == 3
    print("Two rows on the same marked cube:", b, dict(sizes), b2, dict(sizes2))

"""Check the gain transform and its reductions by direct ternary and binary enumeration."""
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, product
from operator import xor
from random import Random


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def character(x):
    return (1, 2, 3)[x % 3]


def divergence(n, edges, values):
    result = [0] * n
    for (u, v), x in zip(edges, values):
        result[u] += x
        result[v] -= x
    return tuple(x % 3 for x in result)


def gradient(color, edges):
    return tuple((color[u] - color[v]) % 3 for u, v in edges)


def components(n, edges):
    classes = list(range(n))
    for u, v in edges:
        a, b = classes[u], classes[v]
        if a != b:
            classes = [a if x == b else x for x in classes]
    return classes


def check_gain_graph(n, edges):
    colors = [(0,) + suffix for suffix in product(range(3), repeat=n-1)]
    demands = [b for b in product(range(3), repeat=n) if sum(b) % 3 == 0]
    flows = [(s, divergence(n, edges, s)) for s in product((-1, 1), repeat=len(edges))]
    trees = [tree for tree in combinations(range(len(edges)), n-1)
             if len(set(components(n, [edges[i] for i in tree]))) == 1]
    checked = caps = 0
    for tail in product(range(3), repeat=len(edges) - n + 1):
        # The first n-1 edges are a tree, so this represents every gain gauge class.
        g = (0,) * (n - 1) + tail
        proper = [c for c in colors if all(a != b for a, b in zip(gradient(c, edges), g))]
        left = defaultdict(int)
        realized = set()
        for s, b in flows:
            left[b] ^= character(dot(g, s))
            realized.add(b)
        for b in demands:
            assert left[b] == reduce(xor, (character(dot(b, c)) for c in proper), 0)
            checked += 1
        if not proper:
            continue
        classes = [tuple((c[v]-proper[0][v]) % 3 for c in proper) for v in range(n)]
        def totals(b):
            return tuple(sum(x for j, x in enumerate(b) if classes[j] == cl) % 3
                         for cl in sorted(set(classes)))
        profiles = {totals(b) for b in demands if left[b]}
        assert not any(totals(b) in profiles and b not in realized for b in demands)
        for tree in trees:
            seen = []
            for size in range(n):
                for indices in combinations(tree, size):
                    if any(f.issubset(indices) for f in seen):
                        continue
                    selected = [edges[i] for i in indices]
                    pattern = Counter(gradient(c, selected) for c in proper)
                    if not any(z % 2 for z in pattern.values()):
                        continue
                    assert len(pattern) == 2**size and all(z % 2 for z in pattern.values())
                    for signs in product((-1, 1), repeat=size):
                        assert totals(divergence(n, selected, signs)) in profiles
                        caps += 1
                    seen.append(set(indices))
            assert seen
    return checked, caps


def check_rigid_quotients():
    n = 4
    edges = list(combinations(range(n), 2))
    orientations = [(0,) + z for z in product(range(3), repeat=n-1)]
    checked = 0
    for signs in product((-1, 1), repeat=len(edges)):
        arcs = [(u,v) if s == 1 else (v,u) for (u,v),s in zip(edges,signs)]
        if any(not any(u in a and v not in a for u,v in arcs)
               for k in range(1,n) for a in combinations(range(n),k)):
            continue
        possible = {tuple(i for i,x in enumerate(gradient(c, arcs)) if x):c
                    for c in orientations if 2 not in gradient(c, arcs)}
        assert len(possible) % 2 == 0
        for supp in sorted(set(possible) - {()}):
            if any(z and set(z) < set(supp) for z in possible):
                continue
            parts = components(n, [edge for i,edge in enumerate(arcs) if i not in supp])
            def constant(c):
                return all(c[i] == c[j] for i in range(n) for j in range(i) if parts[i] == parts[j])
            assert sum(constant(c) for c in possible.values()) == 2
            for i in supp:
                rev = list(arcs)
                rev[i] = rev[i][::-1]
                new = [c for c in orientations if 2 not in gradient(c, rev)]
                assert len(new) % 2 == 0 and sum(map(constant,new)) % 2 == 1
                assert any(not constant(c) for c in new)
                checked += 1
    return checked


def triple_partitions(points):
    if not points:
        yield ()
        return
    first, *tail = points
    for left, right in combinations(tail, 2):
        rest = [x for x in tail if x not in (left, right)]
        for parts in triple_partitions(rest):
            yield ((first, left, right),) + parts


def accepted_selections(groups, fixed_pairs=()):
    candidates = [list(zip(group, group[1:]+group[:1])) for group in groups]
    candidates.extend([[pair] for pair in fixed_pairs])
    for chosen in product(*candidates):
        rank = {a:i for i,a in enumerate(sorted(sum((list(e) for e in chosen), [])))}
        if all((rank[a]-rank[b]) % 2 for a,b in chosen):
            yield chosen


def check_chords():
    families = list(triple_partitions(list(range(9))))
    rng = Random(375)
    for lengths in ([3,3,3,3], [3,3,5], [5,5,3], [3]*5):
        for _ in range(90):
            points = list(range(sum(lengths)))
            rng.shuffle(points)
            groups = []
            for length in lengths:
                groups.append(points[:length])
                points = points[length:]
            families.append(groups)
    choices = 0
    fixed_systems = fixed_choices = 0
    for groups in families:
        count = sum(1 for _ in accepted_selections(groups))
        assert count % 2 == 1
        choices += count
        first = groups[0]
        for pair in zip(first, first[1:]+first[:1]):
            count = sum(1 for _ in accepted_selections(groups[1:], [pair]))
            assert count % 2 == 1
            fixed_systems += 1
            fixed_choices += count
    assert not list(accepted_selections([], [(0, 2), (1, 3)]))
    return len(families), choices, fixed_systems, fixed_choices


def euler_walk(edges):
    adj = defaultdict(list)
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,i))
        adj[v].append((u,i))
    stack = [(edges[0][0], None)]
    used, trail = set(), []
    while stack:
        v, incoming = stack[-1]
        while adj[v] and adj[v][-1][1] in used:
            adj[v].pop()
        if adj[v]:
            w,i = adj[v].pop()
            used.add(i)
            stack.append((w,i))
        else:
            trail.append(stack.pop())
    trail.reverse()
    assert len(used) == len(edges) and trail[0][0] == trail[-1][0]
    return [(trail[j][0], trail[j+1][0], trail[j+1][1]) for j in range(len(edges))]


def check_diamonds(r):
    # Actual sites 4b + (0,1,2,3) stand for the two tips, B, C.
    internal = [(0,2),(0,3),(1,2),(1,3),(2,3)]
    cycle = [4*b+t for t in range(4) for b in range(r)]
    ext = list(zip(cycle, cycle[1:]+cycle[:1])) + [(4*b,4*((b+2)%r)+1) for b in range(r)]
    whole = ext + [(4*b+u,4*b+v) for b in range(r) for u,v in internal]
    assert len(set(tuple(sorted(e)) for e in whole)) == len(whole)
    assert set(Counter(v for e in whole for v in e).values()) == {5}
    def label(v):
        return 3*(v//4)+(0,0,1,2)[v%4]
    labeled = [(label(u),label(v)) for u,v in ext]
    tour = euler_walk(labeled)
    visits = {}
    for j,(v,w,i) in enumerate(tour):
        visits.setdefault(v,j)
    groups = [[visits[3*b+c] for c in range(3)] for b in range(r)]
    selected = next(accepted_selections(groups))
    flips = {j for pair in selected for j in pair}
    ext_flow = [0]*len(ext)
    sign = 1
    for j,(v,w,i) in enumerate(tour):
        if j in flips:
            sign = -sign
        ext_flow[i] = sign if labeled[i] == (v,w) else -sign
    exterior = divergence(4*r, ext, ext_flow)
    library = {divergence(4,internal,s):s for s in product((-1,1),repeat=5)}
    flow = list(ext_flow)
    for b in range(r):
        demand = tuple((-x)%3 for x in exterior[4*b:4*b+4])
        assert (demand[2]-demand[3]) % 3
        flow.extend(library[demand])
    assert set(divergence(4*r,whole,flow)) == {0} and set(flow) == {-1,1}
    return len(whole)


if __name__ == "__main__":
    graphs = [
        (3, [(0,1),(1,2),(0,2)]),
        (4, [(0,1),(1,2),(2,3),(0,2),(1,3)]),
        (4, [(0,1),(1,2),(2,3),(0,2),(1,3),(0,3)]),
        (4, [(0,1),(1,2),(2,3),(0,1),(1,3)]),
    ]
    checks = [check_gain_graph(n,edges) for n,edges in graphs]
    families, choices, fixed_systems, fixed_choices = check_chords()
    print("Gain-demand identities:", sum(a for a,b in checks))
    print("Native signed forest checks:", sum(b for a,b in checks))
    print("Rigid quotient edge reversals:", check_rigid_quotients())
    print("Circular families and admissible selections:", families, choices)
    print("One-fixed-pair systems and admissible selections:", fixed_systems, fixed_choices)
    print("Physical five-regular network orders and edge counts:",
          [(4*r,check_diamonds(r)) for r in (4,5,8,9)])

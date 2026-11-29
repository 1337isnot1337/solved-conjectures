"""Check the private pseudoforest and reserved-cycle constructions."""

from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from verify_alternating_spokes import edges_of, shortage


def forest_paths(n, edges):
    incident = [[] for _ in range(n)]
    for x, y in edges:
        incident[x].append(y)
        incident[y].append(x)
    paired = {}
    starts = []
    for x, adj in enumerate(incident):
        for a, b in zip(adj[::2], adj[1::2]):
            paired[a, x], paired[b, x] = b, a
        if len(adj) % 2:
            starts.append((x, adj[-1]))
    used = set()
    paths = []
    for x, y in starts:
        if frozenset((x, y)) in used:
            continue
        p = [x, y]
        while (p[-2], p[-1]) in paired:
            p.append(paired[p[-2], p[-1]])
        paths.append(p)
        used.update(edges_of(p))
    assert len(used) == len(edges)
    return paths, [len(adj) for adj in incident]


def orient_at_end(p, x):
    return p if p[-1] == x else p[::-1]


def arcs(cycle, x, y):
    i = cycle.index(x)
    cycle = cycle[i:] + cycle[:i]
    j = cycle.index(y)
    return cycle[:j+1], [x, *cycle[:j-1:-1]]


def pair_cost(a, b):
    if a == b == "U":
        return 4
    if "U" in (a, b):
        return 2
    return int(a != b)


def rooted_path(forest, cycle, a):
    adj = defaultdict(list)
    for x, y in forest:
        adj[x].append(y)
        adj[y].append(x)
    todo = [[a]]
    while todo:
        p = todo.pop()
        if p[-1] in cycle:
            return p[::-1]
        todo.extend(p+[y] for y in adj[p[-1]] if len(p) == 1 or y != p[-2])
    raise AssertionError("No attachment root")


def unicyclic(types, forest, cycle):
    ps, deg = forest_paths(len(types), forest)
    odd = [x for x in cycle if deg[x] % 2]
    if odd:
        x = odd[0]
        y = (odd[1] if len(odd) > 1 else
             min((v for v in cycle if v != x), key=lambda v: types[v] == "U"))
        l, r = arcs(cycle, x, y)
        at_x = next(p for p in ps if x in (p[0], p[-1]))
        ps.remove(at_x)
        l = orient_at_end(at_x, x)[:-1] + l
        if len(odd) > 1:
            at_y = next(p for p in ps if y in (p[0], p[-1]))
            ps.remove(at_y)
            l += orient_at_end(at_y, y)[::-1][1:]
        return ps+[l, r], min(2, len(odd))

    if len(cycle) != 3 or any(types[x] != "U" for x in cycle):
        x, y = min(combinations(cycle, 2), key=lambda xy: pair_cost(*(types[v] for v in xy)))
        return ps+list(arcs(cycle, x, y)), 0

    reserved = rooted_path(forest, cycle, types.index(next(k for k in types if k != "U")))
    x = reserved[0]
    y = next(v for v in cycle if v != x)
    reserved_edges = set(edges_of(reserved))
    residual = [(a,b) for a,b in forest if frozenset((a,b)) not in reserved_edges]
    ps, _ = forest_paths(len(types), residual)
    at_x = next(p for p in ps if x in (p[0], p[-1]))
    ps.remove(at_x)
    l, r = arcs(cycle, x, y)
    return ps+[reserved[::-1][:-1]+l, orient_at_end(at_x,x)[:-1]+r], 3


def verify(types, graph, paths):
    assert all(len(p) >= 2 and len(p) == len(set(p)) for p in paths)
    assert Counter(e for p in paths for e in edges_of(p)) == Counter(graph)
    adj = defaultdict(list)
    for i,p in enumerate(paths):
        adj[p[0]].append((i,p[-1]))
        adj[p[-1]].append((i,p[0]))
    assert all(len(neighbors) <= 2 for neighbors in adj.values())
    todo = set(adj)
    loss = 0
    while todo:
        x = next(iter(todo))
        comp = {x}
        stack = [x]
        while stack:
            for _, y in adj[stack.pop()]:
                if y not in comp:
                    stack.append(y)
                    comp.add(y)
        todo -= comp
        ends = [v for v in comp if len(adj[v]) == 1]
        cyclic = not ends
        x = x if cyclic else ends[0]
        word = []
        prev = -1
        while True:
            word.append(types[x])
            nxt = next(((i,y) for i,y in adj[x] if i != prev), None)
            if nxt is None:
                break
            prev, x = nxt
            if len(word) == len(comp):
                assert cyclic
                break
        assert len(word) == len(comp)
        loss += shortage(word, cyclic)
    assert loss <= types.count("U"), (types, paths, loss)


def main():
    rng = Random(583)
    cases = Counter()
    for trial in range(12000):
        k, n = rng.randint(3, 9), rng.randint(9, 22)
        types = [rng.choice("UOE") for _ in range(n)]
        if trial < 400:
            k = 3
            types[:k] = ["U"]*k
            # All cycle roots even; guarantee a reachable dominated vertex.
            types[3] = "O"
            forest = [(0,3),(0,4)] + [(rng.randrange(3,i),i) for i in range(5,n)]
        else:
            forest = [(rng.randrange(i), i) for i in range(k,n)]
            if all(k == "U" for k in types):
                types[-1] = "O"
        cycle = list(range(k))
        paths, branch = unicyclic(types, forest, cycle)
        verify(types, set(edges_of(cycle+[cycle[0]])) |
               {frozenset(e) for e in forest}, paths)
        cases[branch] += 1
    for trial in range(600):
        n = 1
        cycles = []
        forest = []
        for _ in range(rng.randint(2,8)):
            k = rng.randint(4,8)
            cycles.append([0,*range(n,n+k)])
            n += k
        # Attach pairs of leaves without consuming the cycle reserves.
        for v in rng.sample(range(n),min(n,5)):
            forest += [(v,n),(v,n+1)]
            n += 2
        types = [rng.choice("UOE") for _ in range(n)]
        types[0] = "O"
        paths, deg = forest_paths(n,forest)
        graph = {frozenset(e) for e in forest}
        for cycle in cycles:
            assert all(deg[v] % 2 == 0 for v in cycle)
            x,y = min(combinations(cycle[1:],2),key=lambda xy:pair_cost(*(types[v] for v in xy)))
            paths.extend(arcs(cycle,x,y))
            graph.update(edges_of(cycle+[cycle[0]]))
        verify(types,graph,paths)
    print("12,000 unicyclic constructions by proof branch:", sorted(cases.items()))
    print("600 additional multi-cycle constructions")


if __name__ == "__main__":
    main()

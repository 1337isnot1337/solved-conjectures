#!/usr/bin/env python3
"""Check the tree-packing formula, quotient, and actual path removals."""
from itertools import combinations, product


def partitions(n):
    if not n:
        yield ()
        return
    for smaller in partitions(n - 1):
        yield (*smaller, (n - 1,))
        for j, part in enumerate(smaller):
            yield (*smaller[:j], (*part, n - 1), *smaller[j+1:])


def labels(parts):
    return {v: i for i, part in enumerate(parts) for v in part}


def components(n, edges):
    p = list(range(n))
    def root(u):
        while p[u] != u:
            u = p[u]
        return u
    for u, v in edges:
        p[root(u)] = root(v)
    return [root(u) for u in range(n)]


def forest(n, edges):
    out = set()
    for e in sorted(edges):
        a, b = components(n, out)[e[0]], components(n, out)[e[1]]
        if a != b:
            out.add(e)
    return out


def edge(u,v):
    return tuple(sorted((u,v)))


def path_edges(path):
    return {edge(u,v) for u,v in zip(path,path[1:])}


def pair(n, F, marks):
    rep = set(marks)
    adj = [set() for _ in range(n)]
    for u,v in F:
        adj[u].add(v)
        adj[v].add(u)
    seen, paths = set(), []

    def visit(v):
        seen.add(v)
        pending = [[v]] if v in rep else []
        for u in sorted(adj[v] - seen):
            route = visit(u)
            if route:
                pending.append([*route,v])
        while len(pending) >= 2:
            a,b = pending.pop(),pending.pop()
            paths.append(a + b[-2::-1])
        return pending[0] if pending else []

    for v in range(n):
        if v not in seen:
            visit(v)
    return paths


def trial(n, E, S, F, supports):
    marks = [s[0] for s in supports]
    who = {v:i for i,v in enumerate(marks)}
    roots = components(n, F)
    expected = sum(sum(roots[v] == r for v in marks)//2 for r in set(roots))
    routes = pair(n,F,marks)
    assert len(routes) == expected

    used_edges, removed = set(),set()
    attachments = {edge(v,n+i) for i,s in enumerate(supports) for v in s}
    for route in routes:
        a,b = who[route[0]],who[route[-1]]
        start = max(i for i,v in enumerate(route) if v in supports[a])
        stop = next(i for i in range(start+1,len(route)) if route[i] in supports[b])
        new = [*[w for w in supports[a] if w != route[start]], n+a,
               *route[start:stop+1],n+b, *[w for w in supports[b] if w != route[stop]]]
        assert len(new) == len(set(new))
        es = path_edges(new)
        assert not es & (used_edges | S)
        assert es <= E | attachments
        assert all(edge(v,n+i) in es for i in (a,b) for v in supports[i])
        used_edges |= es
        removed.update((n+a,n+b))
    roots = components(n + len(supports), (E | attachments) - used_edges)
    assert len({roots[v] for v in range(len(roots)) if v not in removed}) == 1
    return len(routes)


def edge_connected_3(n,E):
    return all(len(set(components(n,E-set(D)))) == 1
               for D in combinations(sorted(E),2))


def cubic_expansion(n,E):
    names = {}
    X = set()
    next_name = 0
    for v in range(n):
        labels = components(n,{e for e in E if v not in e})
        neighbors = {}
        for e in sorted(E):
            if v in e:
                u = next(w for w in e if w != v)
                neighbors.setdefault(labels[u],[]).append(u)
        order = [p for i in (0,1) for part in neighbors.values() for p in part[i:i+1]]
        order.extend(u for part in neighbors.values() for u in part[2:])
        ports = list(range(next_name,next_name+len(order)))
        for u,j in zip(order,ports):
            names[v,u] = j
        X.update(edge(a,b) for a,b in zip(ports,ports[1:]+ports[:1]))
        next_name += len(ports)
    X.update(edge(names[u,v],names[v,u]) for u,v in E)
    return next_name,X


def path_preserving(n,E,a,b):
    adj = [{x for x in range(n) if edge(x,v) in E} for v in range(n)]
    def visit(v,seen,used):
        if v == b:
            return len(set(components(n,E-used))) == 1
        return any(visit(w,seen|{w},used|{edge(v,w)}) for w in adj[v]-seen)
    return visit(a,{a},set())


def edge_case(n,E):
    N,X = cubic_expansion(n,E)
    assert sum(3 != sum(u in e for e in X) for u in range(N)) == 0
    assert edge_connected_3(N,X)
    for a,b in combinations(range(n),2):
        assert path_preserving(n,E,a,b)

def main():
    n = 5
    possible = list(combinations(range(n),2))
    part_list = [(P,labels(P)) for P in partitions(n)]
    tested = routes = assignments = expansion_cases = 0
    for mask in range(1<<len(possible)):
        E = {e for j,e in enumerate(possible) if mask & (1<<j)}
        if len(set(components(n,E))) != 1:
            continue
        partitions_by_defect = [(2*(len(P)-1)-sum(L[u]!=L[v] for u,v in E),
                                  -len(P),P,L) for P,L in part_list]
        defect, minus_count, P,L = max(partitions_by_defect,key=lambda x:x[:2])
        best,S,F = min((n-len(forest(n,E-set(T))),set(T),forest(n,E-set(T)))
                       for T in combinations(sorted(E),n-1)
                       if len(set(components(n,T))) == 1)
        assert best == defect+1
        crossing = [(L[u],L[v]) for u,v in E if L[u]!=L[v]]
        for k in range(2,len(P)+1):
            for chosen in combinations(range(len(P)),k):
                assert sum(u in chosen and v in chosen for u,v in crossing) <= 2*k-3
        for block in P:
            for parts in partitions(len(block)):
                L2 = {block[v]:i for i,p in enumerate(parts) for v in p}
                cuts = sum(u in L2 and v in L2 and L2[u]!=L2[v] for u,v in E)
                assert cuts >= 2*(len(parts)-1)

        families = [(v,) for v in range(n)] + sorted(E)
        for q in (2,3):
            for supports in combinations(families,q):
                if sum(map(len,supports)) != len(set().union(*map(set,supports))):
                    continue
                for tagged in product(*(tuple(s) for s in supports)):
                    chosen = [(v,*(w for w in s if w!=v))
                              for s,v in zip(supports,tagged)]
                    r = trial(n,E,S,F,chosen)
                    assert r >= max(0,(q-defect)//2)
                    assignments += 1
                    routes += r
        tested += 1
        if edge_connected_3(n,E):
            edge_case(n,E)
            expansion_cases += 1
    # Edges in different blocks share a cut vertex but there is no 2-edge cut.
    for r in (2,3,4):
        blocks = [(0,3*i+1,3*i+2,3*i+3) for i in range(r)]
        E = {e for block in blocks for e in combinations(block,2)}
        edge_case(3*r+1,E)
        expansion_cases += 1
    print(f"{expansion_cases} cubic expansions and all original port pairs passed")
    print(f"{tested} cores, {assignments} marked support assignments, {routes} removed paths passed")


if __name__ == '__main__':
    main()

"""Finite regression of the cut-vertex constructions. Python 3.10+."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product

stats = Counter()


def distances(arcs, start):
    d = {start: 0}
    queue = [start]
    for v in queue:
        for w in arcs[v]:
            if w not in d:
                d[w] = d[v] + 1
                queue.append(w)
    return d


@lru_cache(maxsize=None)
def containing(vertices):
    """Use one bit for each subset, grouped by size and triple containment."""
    by_size = [0] * (len(vertices) + 1)
    triples = {t: 0 for t in combinations(sorted(vertices), 3)}
    items = []
    for size in range(len(vertices) + 1):
        for s in combinations(sorted(vertices), size):
            marker = 1 << len(items)
            items.append(frozenset(s))
            by_size[size] |= marker
            for triple in combinations(s, 3):
                triples[triple] |= marker
    return by_size, triples, items


def maxima(arcs, vertices):
    """Return all maximum sets via directed distances."""
    d = {v: distances(arcs, v) for v in vertices}
    by_size, triples, items = containing(vertices)
    forbidden = 0
    chosen = set(vertices)
    for a in vertices:
        for b in (d[a].keys() & chosen) - {a}:
            for c in (d[b].keys() & chosen) - {b}:
                if d[a][c] == d[a][b] + d[b][c]:
                    forbidden |= triples[tuple(sorted((a, b, c)))]
    for group in reversed(by_size):
        allowed = group & ~forbidden
        if allowed:
            sets = []
            while allowed:
                sets.append(items[(allowed & -allowed).bit_length()-1])
                allowed &= allowed-1
            return sets
    raise RuntimeError("empty graph should admit the empty set")


def orient(arcs, edges, directions):
    for (a, b), forward in zip(edges, directions):
        if forward:
            arcs[a].add(b)
        else:
            arcs[b].add(a)


def path_graphs(path):
    mandatory = list(zip(path, path[1:]))
    extras = [(a, b) for a, b in combinations(path, 2) if (a, b) not in mandatory]
    for flags in product((False, True), repeat=len(extras)):
        yield mandatory + [e for e, yes in zip(extras, flags) if yes]


def sink_identity():
    # Fix 0,...,n-1 with cut vertex z. The left side is the smaller one.
    for n in (7, 8):
        z = 3
        left, right = tuple(range(z)), tuple(range(z+1, n))
        for le, re in product(path_graphs(left), path_graphs(right)):
            if len(le) == 3 or 2*len(re) == len(right)*(len(right)-1):
                continue
            for flags in product((False, True), repeat=len(le + re)):
                arcs = [set() for _ in range(n)]
                orient(arcs, le + re, flags)
                s = len(maxima(arcs, left)[0])
                r = len(maxima(arcs, right)[0])
                optional = [v for v in left+right if abs(v-z) != 1]
                for choice in product((False, True), repeat=len(optional)):
                    d = [a.copy() for a in arcs]
                    d[z-1].add(z)
                    d[z+1].add(z)
                    for v, yes in zip(optional, choice):
                        if yes:
                            d[v].add(z)
                    extends_left = len(maxima(d, left+(z,))[0]) > s
                    extends_right = len(maxima(d, right+(z,))[0]) > r
                    g = len(maxima(d, tuple(range(n)))[0])
                    assert g == s + r + (extends_left and extends_right)
                    stats['sink identities'] += 1


def best_order(graph, vertices):
    """Backtrack over the possible first vertices of a transitive order."""
    def complete(chosen, remaining):
        if not remaining:
            return chosen
        for v in remaining:
            rest = tuple(w for w in remaining if v != w)
            if any(a in graph[v] and b in graph[v] and a not in graph[b]
                   for a in chosen for b in rest):
                continue
            result = complete(chosen+(v,), rest)
            if result is not None:
                return result
        return None

    for size in reversed(range(len(vertices)+1)):
        for subset in combinations(vertices, size):
            result = complete((), subset)
            if result is not None:
                return result
    raise RuntimeError("no transitive subset")


def losing_order(graph, b):
    """Use the ordered induced-path construction in the bridge argument."""
    for v, y in combinations(b, 2):
        both = graph[v] & graph[y] & set(b)
        if y in graph[v] or not both:
            continue
        z = min(both)

        def key(w):
            if w == v:
                group = 0
            elif w in both:
                group = 1
            elif w in graph[v]:
                group = 2
            elif w == y:
                group = 3
            elif w in graph[y]:
                group = 4
            else:
                group = 5
            return group, w not in graph[z]

        return sorted(b, key=key)
    raise RuntimeError("no induced triple")


def clique_cases():
    for k in range(1, 5):
        for m in range(2, min(5, 7-k)+1):
            # V has labels 0..m-1, z=m, U comes next and has k vertices.
            z = m
            v, u = tuple(range(m)), tuple(range(m+1, m+1+k))
            all_vertices = tuple(range(m+1+k))
            for edges in path_graphs(v+(z,)):
                graph = [set() for _ in all_vertices]
                for a, b in edges:
                    graph[a].add(b)
                    graph[b].add(a)
                for size in range(2, m+1):
                    b = v[:size]
                    order = best_order(graph, b)
                    is_clique = all(j in graph[i] for i, j in combinations(b, 2))
                    t = k + len(order)
                    if is_clique:
                        b = b[:-1]
                        order = b
                    a = v[len(b):]+(z,)
                    for flags in product((False, True), repeat=k-1):
                        neighbours = {u[0]} | {x for x, yes in zip(u[1:], flags) if yes}
                        arcs = [set() for _ in all_vertices]
                        arcs[z].update(neighbours)
                        for i, j in combinations(sorted(u, key=neighbours.__contains__), 2):
                            arcs[i].add(j)
                        for i, j in edges:
                            if j in b:
                                rank = order + tuple(x for x in b if x not in order)
                                forward = rank.index(i) < rank.index(j)
                            else:
                                forward = i in a and j == i+1
                            if forward:
                                arcs[i].add(j)
                            else:
                                arcs[j].add(i)
                        stats['clique component cases'] += 1
                        sets = maxima(arcs, all_vertices)
                        assert len(sets[0]) >= t
                        if is_clique:
                            stats['transferred clique vertices'] += 1
                            assert frozenset(u + (a[0],) + b) in sets
                        else:
                            rank = losing_order(graph, b)
                            seen = set()
                            while len(sets[0]) > t:
                                state = tuple(map(frozenset, arcs))
                                assert state not in seen
                                seen.add(state)
                                selected = sets[0]
                                x = next(i for i in rank if i in selected
                                         and any(j in arcs[i] for j in rank[:rank.index(i)]))
                                for j in arcs[x]:
                                    arcs[j].add(x)
                                arcs[x].clear()
                                stats['sink moves'] += 1
                                sets = maxima(arcs, all_vertices)
                        assert len(sets[0]) == t


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    sink_identity()
    clique_cases()
    print(dict(stats))

"""Finite checks of the order lemma and the two-clique argument."""
from itertools import combinations, permutations


def check(ok, *details):
    if not ok:
        raise ValueError(details)


def orders(n):
    """Test connected graphs with no vertex meeting all induced three-vertex paths."""
    pairs = list(combinations(range(n), 2))
    triples = list(combinations(range(n), 3))
    passed = 0
    for bits in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for i, (a, b) in enumerate(pairs):
            if bits >> i & 1:
                adj[a].add(b)
                adj[b].add(a)
        reached = {0}
        queue = [0]
        for u in queue:
            queue.extend(adj[u] - reached)
            reached.update(adj[u])
        if len(reached) < n:
            continue
        paths = []
        for triple in triples:
            v = set(triple)
            ends = [u for u in triple if len(adj[u] & v) == 1]
            if len(ends) == 2 and all(adj[u] & v for u in v):
                paths.append((ends[0], next(iter(v - set(ends))), ends[1]))
        if any(all(v in p for p in paths) for v in range(n)):
            continue
        # rank[i] is the position of vertex i in the candidate order.
        for rank in permutations(range(n)):
            directed = [p for p in paths if min(rank[p[0]], rank[p[2]]) <
                        rank[p[1]] < max(rank[p[0]], rank[p[2]])]
            if all(any(v not in p for p in directed) for v in range(n)):
                passed += 1
                break
        else:
            raise ValueError(adj)
    return passed


def forbidden(n, arcs):
    d = [[n]*n for _ in range(n)]
    for i in range(n):
        d[i][i] = 0
    for i, j in arcs:
        d[i][j] = 1
    for k in range(n):
        for i in range(n):
            if d[i][k] < n:
                for j in range(n):
                    d[i][j] = min(d[i][j], d[i][k]+d[k][j])
    return {frozenset((i, j, k)) for i in range(n) for k in range(n)
            if 2 <= d[i][k] < n for j in range(n)
            if j not in (i, k) and d[i][j]+d[j][k] == d[i][k]}


def two_cliques():
    # Prefix 0,1. The terminal five are the clique C, vertex v and clique D.
    # The last vertex u of C is v's only neighbour in C. The first of D meets v.
    cases = reversals = checks = 0
    for v in (4, 5):
        u = v-1
        for extra in range(2 if v == 4 else 1):
            left = [u] + list(range(2, u))
            right = list(range(v+1, 7))
            fixed = {(0, 1), (1, 2), (u, v), (v+1, v)}
            if extra:
                fixed.add((6, v))
            fixed.update(combinations(left, 2))
            fixed.update(combinations(right, 2))
            optional = [(a, b) for a in range(2) for b in range(2, 7) if (a, b) != (1, 2)]
            for bits in range(1 << len(optional)):
                cases += 1
                arcs = fixed | {e for i, e in enumerate(optional) if bits >> i & 1}
                before = forbidden(7, arcs)
                chosen = set(range(7)) - {u}
                if any(t <= chosen for t in before):
                    continue
                reversals += 1
                after = forbidden(7, (arcs - {(u, v)}) | {(v, u)})
                check(not any(t <= chosen-{v} for t in after), arcs)
                for omit in range(7):
                    check(any(omit not in t for t in after), arcs, omit)
                    checks += 1
    return cases, reversals, checks


def clique_suffix():
    cases = moves = extended = 0
    for a in range(1, 4):
        for b in range(1, 5):
            n = a+b
            selected = {0} | set(range(a, n))
            fixed = {(i, i+1) for i in range(a)}
            extra = [(i, j) for i in range(a) for j in range(a, n)
                     if (i, j) not in fixed]
            if a == 3:
                extra.append((2, 0))
            for bits in range(1 << len(extra)):
                cases += 1
                arcs = fixed | {e for i, e in enumerate(extra) if bits >> i & 1}
                first = {j: min((i for i in range(a) if (i, j) in arcs), default=n)
                         for j in range(a, n)}
                order = sorted(first, key=first.get, reverse=True)
                arcs.update(combinations(order, 2))
                bad = forbidden(n, arcs)
                check(not any(t <= selected for t in bad), arcs)
                h = order[0]
                if first[h] == n:
                    if all(any(t.issubset(m) for t in bad)
                           for m in combinations(range(n), b+2)):
                        continue
                    moves += 1
                    arcs = {(j, i) if i == h else (i, j) for i, j in arcs}
                else:
                    extended += 1
                    # Appending x=a reverses the incoming chords from A.
                    arcs = {(j, i) if j == a and i != a-1 else (i, j) for i, j in arcs}
                bad = forbidden(n, arcs)
                check(any(not any(t.issubset(m) for t in bad)
                          for m in combinations(range(n), b+1)), arcs)
                check(all(any(t.issubset(m) for t in bad)
                          for m in combinations(range(n), b+2)), arcs)
    return cases, moves, extended


if __name__ == "__main__":
    small = [orders(n) for n in (5, 6)]
    check(small == [377, 23652], small)
    print("order checks at five and six vertices", small)
    clique = clique_suffix()
    check(clique == (4865, 389, 3284), clique)
    print("clique inputs, sink moves, extensions", clique)
    result = two_cliques()
    check(result == (1536, 115, 805), result)
    print("two-clique inputs, reversals, upper-bound checks", result)

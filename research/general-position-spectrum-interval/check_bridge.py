"""Check the ordering lemma and construct the scores in BRIDGE.md."""
import sys
from itertools import combinations, permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_universal import check, gp


def graphs(n, required, optional):
    for mask in range(1 << len(optional)):
        edges = required | {e for i, e in enumerate(optional) if mask >> i & 1}
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        yield edges, adj


def transitive(order, adj):
    return all(x not in adj[y] or z not in adj[y] or x in adj[z]
               for x, y, z in combinations(order, 3))


def priority(vertices, adj, v, z, y):
    def key(x):
        if x == v:
            block = 1
        elif x in adj[v]:
            block = 2 if x in adj[y] else 3
        elif x == y:
            block = 4
        else:
            block = 5 if x in adj[y] else 6
        return block, x not in adj[z], x
    return sorted(vertices, key=key)


def orders():
    count = extensions = 0
    for n in range(3, 7):
        optional = [(i, j) for i, j in combinations(range(n), 2) if j >= 3]
        for edges, adj in graphs(n, {(0, 1), (1, 2)}, optional):
            count += 1
            order = priority(range(n), adj, 0, 1, 2)
            for size in range(n+1):
                for s in combinations(order, size):
                    if not transitive(s, adj):
                        continue
                    if 0 not in s:
                        extended = s+(0,)
                    elif 2 not in s:
                        extended = s[1:]+(0, 2)
                    else:
                        extended = s+(1,)
                    check(len(set(extended)) == size+1 and set(s) <= set(extended)
                          and transitive(extended, adj), edges, s, extended)
                    extensions += 1
    return count, extensions


def best(vertices, adj):
    """Largest transitively orientable subset, by linear extension search."""
    def extend(prefix, tail):
        if not tail:
            return prefix
        for x in tail:
            # Test triples with x in the middle before ordering the tail.
            if all(v in adj[u] for u in prefix if x in adj[u]
                   for v in tail if x in adj[v]):
                result = extend(prefix+(x,), tuple(t for t in tail if t != x))
                if result is not None:
                    return result

    for size in range(len(vertices), -1, -1):
        for subset in combinations(vertices, size):
            result = extend((), subset)
            if result is not None:
                check(transitive(result, adj), adj, result)
                return result


def construct(edges, adj, t, left, right, reverse):
    n = len(adj)
    pos = {}
    order = []
    for part in (range(left), range(n-right, n)):
        chosen = best(part, adj)
        pos.update({v: i for i, v in enumerate(chosen)})
        pos.update({v: n+v for v in part if v not in pos})
        triple = next(((v, z, y) for v, z, y in permutations(part, 3)
                       if v in adj[z] and y in adj[z] and y not in adj[v]), None)
        if triple is not None:
            order.extend(priority(part, adj, *triple))

    # Geodesic on the middle segment, all cut edges pointing outward.
    arcs = set()
    for i, j in edges:
        if i in pos and j in pos:
            forward = pos[i] < pos[j]
        elif i in pos or j in pos:
            forward = j in pos
        else:
            forward = (i+1 == j) != reverse
        arcs.add((i, j) if forward else (j, i))

    # Find a weight-increasing sink move preserving the threshold.
    moves = 0
    while gp(n, arcs) > t:
        for idx, v in enumerate(order):
            if any((v, u) in arcs for u in order[:idx]):
                candidate = {(y, x) if x == v else (x, y) for x, y in arcs}
                if gp(n, candidate) >= t:
                    arcs = candidate
                    moves += 1
                    break
        else:
            raise ValueError((edges, t, arcs))
    check(gp(n, arcs) == t, edges, t, arcs)
    return moves


def clique(part, adj):
    return all(y in adj[x] for x, y in combinations(part, 2))


def split(adj, cut, t, maximum):
    n = len(adj)
    if t == maximum-1:
        return n, 0, False, "maximum minus one"
    u = range(cut-1)
    v = range(cut+1, n)
    cap_u, cap_v = len(best(u, adj)), len(best(v, adj))
    if t-1 <= cap_u:
        i = next(i for i in range(1, cut) if len(best(range(i), adj)) == t-1)
        return i-int(clique(range(i), adj)), 0, False, "one end"
    if t-1 <= cap_v:
        j = next(j for j in range(n-1, cut, -1) if len(best(range(j, n), adj)) == t-1)
        return 0, n-j-int(clique(range(j, n), adj)), True, "one end"

    j = next(j for j in range(n-1, cut, -1) if len(best(range(j, n), adj)) == t-cap_u)
    if clique(u, adj):
        return len(u)-2, n-j, True, "two ends, clique"
    if clique(range(j, n), adj):
        return len(u), n-j-2, False, "two ends, clique"
    return len(u), n-j, False, "two ends, neither clique"


def bridges():
    count = moves = 0
    cases = {}
    for n in range(2, 9):
        # All orders through seven and the balanced cut on eight vertices.
        # Labels in Hamilton order, with bridge (cut-1,cut).
        path = {(i, i+1) for i in range(n-1)}
        for cut in (range(1, n) if n <= 7 else [4]):
            optional = [(x, y) for x, y in combinations(range(n), 2)
                        if y > x+1 and not x < cut <= y]
            for edges, adj in graphs(n, path, optional):
                count += 1
                maximum = len(best(range(n), adj))
                for t in range(3, maximum):
                    left, right, reverse, kind = split(adj, cut, t, maximum)
                    moves += construct(edges, adj, t, left, right, reverse)
                    cases[kind] = cases.get(kind, 0)+1
    return count, cases, moves


if __name__ == "__main__":
    a, b = orders()
    n, cases, moves = bridges()
    check((a, b, n, moves) == (4233, 183215, 2448, 5333), a, b, n, moves)
    check(cases == {"maximum minus one": 2445, "one end": 6616,
                    "two ends, clique": 148, "two ends, neither clique": 16}, cases)
    print("ordered graphs, extensions", a, b)
    print("bridge cases, intermediate scores, sink moves", n, cases, moves)

"""Supplementary exact checks for the cycle averages in GAP.md.

Every tested equality is an identity of quadratic forms on vertex values.
The proof does not require the examples. Run with Python 3 and no -O.
"""

from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor


def examples():
    for s in range(3, 9):
        n = 2 * s
        graph = [{(i - 1) % n, (i + 1) % n} for i in range(n)]
        yield f"cycle {n}", graph, s, 0, 2

    # Disjoint triples, first all of them, then excluding the Fano lines.
    for trim in (False, True):
        triples = [set(t) for t in combinations(range(1, 8), 3)
                   if not trim or reduce(xor, t)]
        graph = [{i for i, y in enumerate(triples) if not x & y} for x in triples]
        yield f"triples {len(graph)}", graph, 4 if trim else 3, int(trim), 2

    # Four anticommuting involutions on signed words, then their product.
    def step(x, i):
        parity = bin(x & ((1 << i) - 1)).count("1") % 2
        return x ^ (1 << i) ^ (parity << 4)

    graph = []
    for x in range(32):
        fifth = reduce(step, range(4), x)
        graph.append({step(x, i) for i in range(4)} | {fifth})
    yield "signed words", graph, 3, 3, 4

    # Incidence of two-subsets of a six-set and its partitions into pairs.
    pairs = list(combinations(range(6), 2))
    matchings = [m for m in combinations(range(15), 3)
                 if len(set().union(*(pairs[i] for i in m))) == 6]
    graph = [{15 + j for j, m in enumerate(matchings) if i in m} for i in range(15)]
    graph += [set(m) for m in matchings]
    yield "pairs and partitions", graph, 4, 0, 3


def check(graph, s, a, c):
    n = len(graph)
    k, = set(map(len, graph))
    r = k - 1
    ell = s - 1
    q = s // 2
    h = s - q
    count = (c - 1) * r + a * (a - c)
    for x, nbr in enumerate(graph):
        assert x not in nbr and all(x in graph[y] for y in nbr)

    # A term [i,j] stands for f(i)-f(j). Store coefficients of f(i)*f(j)
    # at sorted pairs of indices. All forms use the common scale n*|Z|.
    first = Counter()
    middle = Counter()
    opposite = Counter()
    extra = Counter()

    def add(form, u, v, weight=1):
        for i, sign_i in ((u[0], 1), (u[1], -1)):
            for j, sign_j in ((v[0], 1), (v[1], -1)):
                form[min(i, j), max(i, j)] += sign_i * sign_j * weight

    for x in range(n):
        layers = [{x}]
        parent = {}
        for i in range(1, s + 1):
            if i < s:
                assert all(not (graph[v] & layers[-1]) for v in layers[-1])
            new = set().union(*(graph[v] for v in layers[-1])) - set().union(*layers)
            for v in new:
                back = graph[v] & layers[-1]
                if i < s:
                    parent[v], = back
                else:
                    assert len(back) == c
            layers.append(new)

        zset, uset = layers[ell:]
        assert len(zset) == k * r**(ell - 1)
        assert len(uset) * c == (r - a) * len(zset)
        Q, H, Z, G = {}, {}, {}, {}
        for z in zset:
            path = [z]
            while path[-1] != x:
                path.append(parent[path[-1]])
            path.reverse()
            Q[z], H[z], Z[z] = (path[q], x), (path[h], x), (z, x)
            G[z] = (path[h], path[q])
            assert len(graph[z] & zset) == a
            assert len(graph[z] & uset) == r - a

        for z in zset:
            for w in graph[z] & zset:
                # 2<Q,FZ> = a (M_q + M_ell - M_h)
                add(first, Q[z], Z[w], 2)
                # 2<J,FZ> = a M_ell
                add(middle, Q[z], Z[w])
                add(middle, H[z], Z[w])
            for e, t in ((Q[z], -a), (Z[z], -a), (H[z], a)):
                add(first, e, e, t)
            add(middle, Z[z], Z[z], -a)

            # Twice <Q,(R+F^2)H> and <G,(R+F^2)G>.
            for y in graph[z] & (zset | uset):
                for w in graph[y] & zset:
                    add(opposite, Q[z], H[w], 2)
                    add(extra, G[z], G[w])
            add(opposite, Q[z], H[z], -2 * r)
            for e in (Q[z], H[z]):
                add(opposite, e, e, -count)
            add(opposite, Z[z], Z[z], a * (a - c))
            add(extra, G[z], G[z], -r)
            if h != q:
                add(extra, Z[z], Z[z], (c - 1) * r)
            # r*M_s counts all nonbacktracking extensions.
            for w in graph[z] - {parent[z]}:
                add(opposite, (w, x), (w, x), c - 1)
                if h != q:
                    add(extra, (w, x), (w, x), 1 - c)

    for form in (first, middle, opposite, extra):
        assert all(v == 0 for v in form.values())


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O to run the checks.")
    for name, graph, s, a, c in examples():
        check(graph, s, a, c)
        print(f"{name}, (s,c,a,k)={(s,c,a,len(graph[0]))}: all four forms passed")


if __name__ == "__main__":
    main()

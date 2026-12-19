"""Check shadow criteria by independent direct colourings. Python 3.10+."""
from itertools import combinations, product


def cycle(n):
    return [{(i - 1) % n, (i + 1) % n} for i in range(n)]


def augment(graph, chosen, r):
    n = len(graph)
    out = [s.copy() for s in graph]
    if r == 1:
        out.append(set())
        blocks = [{n}]
    else:
        assert r == 2
        out.extend([{n + 1}, {n}, set()])
        blocks = [{n, n + 2}, {n + 1, n + 2}]
    for x in chosen:
        for block in blocks:
            nbrs = graph[x] | block
            for w in nbrs:
                out[w].add(len(out))
            out.append(nbrs)
    return out


def colours(graph, k):
    """All proper colourings up to palette permutations, saturation order."""
    f = [-1] * len(graph)

    def search(left, used):
        if not left:
            yield tuple(f)
            return
        avoid = {x: {f[y] for y in graph[x] if f[y] >= 0} for x in left}
        x = max(left, key=lambda v: (len(avoid[v]), len(graph[v]), -v))
        for c in range(min(used + 1, k)):
            if c not in avoid[x]:
                f[x] = c
                yield from search(left - {x}, max(used, c + 1))
                f[x] = -1

    yield from search(set(range(len(graph))), 0)


def path_check(graph, lists, pair, T, W):
    # Enumerate alternatives. Search for an odd walk by alternating the
    # unrestricted and equal-alternative steps in the induced bipartite graph.
    flex = sorted(T - W)
    choices = [lists[x] - pair for x in flex]
    for values in product(*choices):
        a = dict(zip(flex, values))
        seen = set(W)
        stack = list(W)
        while stack:
            u = stack.pop()
            if graph[u] & W:
                break
            for x in graph[u] & T:
                for y in graph[x] & (T - seen):
                    if a[x] == a[y]:
                        stack.append(y)
                        seen.add(y)
        else:
            raise AssertionError("no alternating path")


def check(name, graph, k):
    V = set(range(len(graph)))
    assert not any(graph[u] & graph[v] for u in V for v in graph[u])
    assert next(colours(graph, k - 1), None) is None
    fs = list(colours(graph, k))
    assert fs
    for r in [1, 2]:
        sets = set()
        for f in fs:
            lists = [set(range(k)) - {f[w] for w in graph[x]} for x in range(len(graph))]
            for A in combinations(range(k), r):
                pair = set(A)
                W = frozenset(x for x in V if lists[x] <= pair)
                assert W
                sets.add(W)
                if r == 2:
                    path_check(graph, lists, pair, {x for x in V if f[x] in A}, W)
        optimum = len(V)
        direct = 0
        for t in range(len(V) + 1):
            for S in combinations(sorted(V), t):
                hit = all(not X.isdisjoint(S) for X in sets)
                improves = hit and t < optimum
                if improves:
                    optimum = t
                if improves or len(V) <= 7 or t in {0, 1, len(V) - 1, len(V)}:
                    J = augment(graph, S, r)
                    assert not any(J[u] & J[v] for u in range(len(J)) for v in J[u])
                    assert (next(colours(J, k), None) is None) == hit
                    direct += 1
        print(name, "r", r, "colourings", len(fs), "sets", len(sets),
              "transversal", optimum, "direct tests", direct)


if __name__ == "__main__":
    check("C5", cycle(5), 3)
    check("C7", cycle(7), 3)
    check("Grotzsch", augment(cycle(5), range(5), 1), 4)

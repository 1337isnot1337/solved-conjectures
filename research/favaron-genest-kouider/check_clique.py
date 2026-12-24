"""Check the local construction and the K_{5,5} example. Python 3.10+."""

from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")
counts = []
for n in (3, 5, 7, 11, 13, 17):
    m = n // 2

    # Reserve zero for the path ending at the replaced vertex.
    @lru_cache(None)
    def seat(diff, avail):
        if not diff:
            return ()
        b = diff[0]
        for a in range(1, n):
            y = (a + b) % n
            mask = (1 << a) | (1 << y)
            if avail & mask == mask:
                r = seat(diff[1:], avail ^ mask)
                if r is not None:
                    return ((a, y),) + r

    count = 0
    for lens in combinations_with_replacement(range(1, m + 1), m):
        # Step i needs a forward arc of the given shorter length.
        pairs = seat(tuple(i * j % n for i, j in enumerate(lens, 1)), (1 << n) - 2)
        assert pairs and sorted(sum(pairs, ())) == list(range(1, n))
        E = []
        for i, (a, b) in enumerate(pairs, 1):
            for x, y, t in ((a, b, lens[i - 1]), (b, a, n - lens[i - 1])):
                p = [(x + i * j) % n for j in range(t + 1)]
                assert p[-1] == y and len(set(p)) == len(p)
                E.extend(tuple(sorted(e)) for e in zip(p, p[1:]))
        assert sorted(E) == list(combinations(range(n), 2))
        count += 1
    counts.append(count)
    print(n, count, flush=True)
assert counts == [1, 3, 10, 126, 462, 6435]
print("Total fragment multisets", sum(counts))


# Expand the first vertex of K_{5,5}. Clique 0..4, opposite class 5..9,
# remaining four vertices of the original class 10..13.
def edge(u, v):
    return tuple(sorted((u, v)))


def graph_example():
    clique = set(combinations(range(5), 2))
    links = {(i, i + 5) for i in range(5)}
    bipartite = {(v, u) for u in range(10, 14) for v in range(5, 10)}
    graph = clique | links | bipartite
    assert all(sum(v in e for e in graph) == 5 for v in range(14))

    # Five translates of (A0,B0,A-1,B1,A-2,B2), splitting at A0.
    fragments = []
    paths = []
    for i in range(5):
        vs = [v for j in range(3) for v in ((i - j - 1) % 5 + 10, 5 + (i + j) % 5)]
        if 14 not in vs:
            paths.append(vs)
            continue
        cut = vs.index(14)
        for xs in (vs[:cut], vs[cut + 1 :][::-1]):
            if xs:
                fragments.append(xs + [xs[-1] - 5])
    assert sorted(len(p) - 1 for p in fragments) == [1, 2, 3, 4, 5]

    def finish(todo, available):
        if not todo:
            return [] if not available else None
        path = todo[0]
        for extra in permutations(range(5), 6 - len(path)):
            trial = path + list(extra)
            if len(set(trial)) != 6:
                continue
            used = {edge(x, y) for x, y in zip(trial[len(path) - 1 :], extra)}
            if used <= available:
                tail = finish(todo[1:], available - used)
                if tail is not None:
                    return [trial] + tail

    completed = finish(fragments, clique)
    assert completed is not None
    paths.extend(completed)
    assert all(len(p) == len(set(p)) == 6 for p in paths)
    assert sorted(edge(u, v) for p in paths for u, v in zip(p, p[1:])) == sorted(graph)

    # A perfect matching has one link, two clique edges and a bijection
    # between the remaining classes. Check the local obstructions for each.
    count = 0
    for port in range(5):
        others = sorted(set(range(5)) - {port})
        a = others[0]
        for b in others[1:]:
            c, d = sorted(set(others) - {a, b})
            for order in permutations(others):
                M = {edge(a, b), edge(c, d), edge(port, port + 5)}
                M.update((v + 5, u) for u, v in enumerate(order, 10))
                assert M <= graph and len(set().union(*M)) == 14
                diamond = set(combinations(sorted(others), 2)) - {edge(c, d)}
                tri = {edge(a, b), edge(b, port), edge(port, a)}
                square = {edge(a, b), edge(b, c), edge(c, port), edge(port, a)}
                assert diamond <= clique and diamond & M == {edge(a, b)}
                assert tri <= clique and square <= clique
                assert tri & M == square & M == {edge(a, b)}
                count += 1
    assert count == 360
    print(
        "Expanded K_{5,5}:", len(paths), "paths and", count, "perfect matchings checked"
    )


graph_example()

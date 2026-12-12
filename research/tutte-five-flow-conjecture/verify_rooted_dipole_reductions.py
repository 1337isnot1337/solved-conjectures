"""Check the rooted deletion identity on each ordered edge and neighboring arm."""

from collections import Counter
from itertools import combinations

from verify_two_site_dipole_correlations import flows


def rooted_rows(n, edges, source, marked):
    u, v = edges[marked]
    opened = edges[:marked] + edges[marked + 1:] + [(u, n), (n, v)]
    demand = [0] * (n + 1)
    demand[source] = 3
    demand[n] = -3
    return sum(stars[source] == [1, 1, 1] for _, stars in flows(n + 1, opened, demand))


def suppress(n, edges, u, v):
    owners = [w for w in range(n) if w not in (u, v)]
    labels = {w: i for i, w in enumerate(owners)}
    kept = [(labels[a], labels[b]) for a, b in edges if a in labels and b in labels]
    arms = []
    for end in (u, v):
        pair = tuple(b if a == end else a for a, b in edges
                     if end in (a, b) and (a in labels or b in labels))
        assert len(pair) == 2
        kept.append(tuple(labels[w] for w in pair))
        arms.append(pair)
    return kept, arms, labels


def circuits(n, edges):
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    for first in range(n):
        pending = [(first,)]
        while pending:
            path = pending.pop()
            for v in neighbors[path[-1]]:
                if v == first and len(path) >= 3 and path[1] < path[-1]:
                    yield tuple(zip(path, path[1:] + (first,)))
                elif v > first and v not in path:
                    pending.append(path + (v,))


def check_deletion(n, edges):
    cycles = list(circuits(n, edges))
    mixed = Counter()
    total = 0
    for values, stars in flows(n, edges, [0] * n):
        total += 1
        repeated = [next(x for x in star if star.count(x) == 2) for star in stars]
        ordinary_arms = [set() for _ in range(n)]
        for x, (a, b) in zip(values, edges):
            if x == repeated[a]:
                ordinary_arms[a].add(b)
            if -x % 5 == repeated[b]:
                ordinary_arms[b].add(a)
        directed_mixed = set()
        for u, pair in enumerate(ordinary_arms):
            assert len(pair) == 2
            for s in pair:
                if u not in ordinary_arms[s]:
                    v, = pair - {s}
                    mixed[u, v, s] += 1
                    directed_mixed.add((s, u))
        for cycle in cycles:
            forward = sum((a, b) in directed_mixed for a, b in cycle)
            backward = sum((b, a) in directed_mixed for a, b in cycle)
            assert (forward - backward - 2 * len(cycle)) % 4 == 0
            assert len(cycle) % 2 == 0 or forward + backward >= 2

    cases = 0
    for u, v in edges:
        kept, (left, right), labels = suppress(n, edges, u, v)
        for head, tail, roots, wire in (
                (u, v, left, len(kept) - 1), (v, u, right, len(kept) - 2)):
            for s in roots:
                assert 4 * rooted_rows(n - 2, kept, labels[s], wire) == mixed[head, tail, s]
                cases += 1
    return total, sum(mixed.values()), cases


def main():
    tetrahedron = list(combinations(range(4), 2))
    triangle = [(0, 1), (1, 2), (2, 0)]
    prism = triangle + [(a + 3, b + 3) for a, b in triangle] + [(i, i + 3) for i in range(3)]
    two_sum = tetrahedron[1:] + [(a + 4, b + 4) for a, b in tetrahedron[1:]] + [(0, 4), (1, 5)]
    bipartite = [(a, b) for a in range(3) for b in range(3, 6)]
    petersen = ([(i, (i + 1) % 5) for i in range(5)] +
                [(i + 5, (i + 2) % 5 + 5) for i in range(5)] + [(i, i + 5) for i in range(5)])
    sums = [0, 0, 0]
    for name, n, edges in (("K4", 4, tetrahedron), ("prism", 6, prism),
                           ("K3,3", 6, bipartite), ("Petersen", 10, petersen)):
        counts = check_deletion(n, edges)
        sums = [a + b for a, b in zip(sums, counts)]
        print(name, "ordinary flows, mixed incidences, rooted identities:", counts)

    positive = 0
    for n, edges in ((4, tetrahedron), (8, two_sum), (6, prism), (6, bipartite)):
        for s in range(n):
            for i in range(len(edges)):
                assert rooted_rows(n, edges, s, i) > 0
                positive += 1
    print("Totals:", tuple(sums), "and", positive, "positive block tests")


if __name__ == "__main__":
    main()

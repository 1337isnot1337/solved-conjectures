"""Standalone check of the five induced patterns in EXTENSION.md."""

from itertools import combinations
from math import comb
from pathlib import Path
from sys import argv

from check_pairs import graph

# Index, lower-triangle code, extra vertices, edges on them, outside-degree defect.
TYPES = (
    (505551, 73878305823386, "bcegh", "bg eg", 6),
    (512180, 5916566571523868, "bcehv", "ch 1v bv ev", 9),
    (507427, 40417159776931, "abegh", "bg eg ah", 1),
    (502504, 18017878526287832, "bdegh", "bg eg dh", 1),
    (511498, 9053690286095328, "bcegv", "bg eg 1v bv ev", 3),
)


def build(sites, edges):
    G = graph([])
    keep = set("012345" + sites)
    W = {i: G.get(i, set()) & keep for i in keep}
    for i, j in edges.split():
        W[i].add(j)
        W[j].add(i)
    for i, j in combinations(keep, 2):
        assert len(W[i] & W[j]) + (j in W[i]) <= 2
    return W


def matches(G, code):
    """Direct induced match to packed lower triangle, testing edge and nonedge."""
    H = [set() for _ in G]
    for i in reversed(range(len(G))):
        for j in reversed(range(i)):
            if code & 1:
                H[i].add(j)
                H[j].add(i)
            code >>= 1
    assert not code
    names = sorted(G, key=lambda i: -len(G[i]))

    def visit(mapping):
        if len(mapping) == len(names):
            return True
        x = names[len(mapping)]
        for i, row in enumerate(H):
            if i in mapping.values() or len(row) != len(G[x]):
                continue
            if all((y in G[x]) == (j in row) for y, j in mapping.items()):
                if visit({**mapping, x: i}):
                    return True
        return False

    return visit({})


def defect(G):
    n = len(G)
    d = [len(row) for row in G.values()]
    return 99 + n * n - 16 * n + sum(d) // 2 - sum(comb(k, 2) for k in d)


def images(G):
    """List unordered triangle pairs with the same contact sizes as the original."""
    tri = [set(t) for t in combinations(G, 3) if all(y in G[x] for x, y in combinations(t, 2))]
    target = sorted(len(row & set("012345")) for x, row in G.items() if x not in "012345")
    for T, L in combinations(tri, 2):
        if T & L or sum(len(G[x] & L) for x in T) != 2:
            continue
        if sorted(len(G[x] & (T | L)) for x in G.keys() - (T | L)) == target:
            yield T | L


def main():
    for index, code, sites, edges, value in TYPES:
        G = build(sites, edges)
        assert matches(G, code) and defect(G) == value
        if index == 507427:
            assert sorted(map(len, G.values())) == [3] * 6 + [4] + [5] * 4
        if index == 502504:
            assert sorted(map(len, G.values())) == [3] * 5 + [4] * 4 + [5, 6]
        if index in (505551, 512180):
            assert list(images(G)) == [set("012345")]
    K = build("bceghv", "bg eg ch 1v bv ev")
    assert defect(K) == 0 and sorted(map(len, K.values())) == [3] * 3 + [4] * 6 + [5] * 3
    print("Five catalogue matches, two unique target roots, and the twelve-set defect verified.")
    for filename in argv[1:]:
        counts = list(map(int, Path(filename).read_text().split()))
        values = [counts[i] for i, *_ in TYPES]
        print(Path(filename).name, values, sum(values[:2]) - sum(values[2:]))


if __name__ == "__main__":
    main()

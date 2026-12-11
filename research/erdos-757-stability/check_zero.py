"""Exhaustive checks on the two ten-point examples in ZERO.md."""

from itertools import combinations, product


def check(name, triples, expected_count):
    edges = list(map(frozenset, triples.split()))
    vertices = sorted(set().union(*edges))
    degree = {v: sum(v in e for e in edges) for v in vertices}
    assert len(vertices) == 10 and len(edges) == 7
    assert min(degree.values()) == 1 and max(degree.values()) == 3
    assert all(len(e) == 3 for e in edges)
    assert all(len(e & f) <= 1 for e, f in combinations(edges, 2))
    for k in range(1, len(edges) + 1):
        for family in combinations(edges, k):
            assert len(set().union(*family)) >= k + 2
    for v in vertices:
        if degree[v] == 3:
            pairs = [e - {v} for e in edges if v in e]
            neighbors = set().union(*pairs)
            for triple in product(*pairs):
                assert set(triple) not in edges or neighbors - set(triple) not in edges
    for k in range(5):
        covers = [set(t) for t in combinations(vertices, k)
                  if all(e.intersection(t) for e in edges)]
        if covers:
            break
    assert k == 4 and len(covers) == expected_count
    assert 3 * len(vertices) + 2 * len(edges) == 11 * k
    forbidden = ["".join(pair) for pair in combinations(vertices, 2)
                 if not any(set(pair) <= t for t in covers)]
    assert forbidden == ["uz", "vz"]
    print(name, "minimum size", k, "count", len(covers), "incompatible", *forbidden)


if __name__ == "__main__":
    check("A", "zuv ura vrb qrc qad qbe cde", 32)
    check("B", "zuv uth vty hab hcd tac ybd", 33)

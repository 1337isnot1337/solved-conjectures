"""Check matching-face dimensions and odd-field load ranks on labelled multigraphs."""

from itertools import combinations


def rank(rows, prime):
    basis = {}
    for row in rows:
        row = [entry % prime for entry in row]
        for i in range(len(row)):
            entry = row[i]
            if entry == 0:
                continue
            if i in basis:
                row = [(x - entry * y) % prime for x, y in zip(row, basis[i])]
            else:
                inverse = pow(entry, -1, prime)
                basis[i] = [x * inverse % prime for x in row]
                break
    return len(basis)


def perfect_matchings(edges, vertices):
    if not vertices:
        yield frozenset()
        return
    start = min(vertices)
    for edge, (u, v) in enumerate(edges):
        if start in (u, v) and u in vertices and v in vertices:
            for rest in perfect_matchings(edges, vertices - {u, v}):
                yield rest | {edge}


def check(name, n, edges, expected_binary):
    # List one shore of each cut by keeping site n-1 outside.
    cuts = [[((mask >> u) ^ (mask >> v)) & 1 for u, v in edges]
            for mask in range(1, 1 << (n - 1))]
    assert min(map(sum, cuts)) >= 4
    assert all(sum(v in edge for edge in edges) == 5 for v in range(n))
    tight = [row for row in cuts if sum(row) == 5]
    matchings = list(perfect_matchings(edges, set(range(n))))
    face = [m for m in matchings if all(sum(row[e] for e in m) == 1 for row in tight)]
    face_rows = [[int(e in m) for e in range(len(edges))] for m in face]
    differences = [[x - y for x, y in zip(row, face_rows[0])] for row in face_rows[1:]]
    contains_ones = rank(face_rows + [[1] * len(edges)], 2) == rank(face_rows, 2)
    assert contains_ones == expected_binary
    for prime in (3, 5, 7):
        base = rank(tight, prime)
        assert rank(differences, prime) == len(edges) - base
        for test in ([row for row in cuts if sum(row) == 7], cuts[::11]):
            profiles = [[sum(row[e] for e in m) for row in test] for m in face]
            variations = [[x - y for x, y in zip(z, profiles[0])] for z in profiles[1:]]
            assert rank(variations, prime) == rank(tight + test, prime) - base
            if prime == 5:
                assert rank(variations + [[sum(row) for row in test]], prime) == rank(variations, prime)
    print(f"{name}: {len(face)}/{len(matchings)} tight matchings, "
          f"{len(tight) - n} nontrivial five-cuts, binary span contains ones: {contains_ones}")


def main():
    check("complete six-site graph", 6, list(combinations(range(6), 2)), True)
    joined = list(combinations(range(5), 2)) + list(combinations(range(5, 10), 2))
    joined.extend((i, i + 5) for i in range(5))
    check("two five-port clique banks", 10, joined, True)
    crossed = [(0, 1)] * 3 + [(2, 3)] * 3 + [(4, 5)]
    crossed.extend((u, v) for u in range(4) for v in (4, 5))
    check("crossing five-cuts", 6, crossed, True)
    petersen = [(i, (i + 1) % 5) for i in range(5)]
    petersen.extend((i + 5, (i + 2) % 5 + 5) for i in range(5))
    petersen.extend([(i, i + 5) for i in range(5)] * 3)
    check("quintic Petersen thickening", 10, petersen, False)


if __name__ == "__main__":
    main()

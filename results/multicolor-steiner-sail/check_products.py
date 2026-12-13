"""Exact checks for tuple-records.md and induced-products.md. Python 3.12."""

from collections import defaultdict
from itertools import combinations, permutations, product
from math import prod


def edge(x, y):
    return (x, y) if x < y else (y, x)


def nonabelian():
    group = list(permutations(range(4)))

    def difference(x, y):
        return tuple(x.index(a) for a in y)

    count = 0
    for x, y, z in permutations(group, 3):
        u, v = difference(x, y), difference(x, z)
        assert difference(y, z) == difference(u, v)
        count += 1
    return count


def records(vertices, labels):
    # Verify that two good tuples with the same record extend injectively.
    partners = defaultdict(dict)
    for (x, y), m in labels.items():
        assert x not in partners[m] and y not in partners[m]
        partners[m][x] = y
        partners[m][y] = x

    def good(p):
        for i, j in combinations(range(len(p)), 2):
            m = labels.get(edge(p[i], p[j]))
            if m is None or any(v not in partners[m] for v in p[j + 1:]):
                return False
        return True

    counts = []
    for j in range(1, 5):
        bins = defaultdict(list)
        for p in permutations(vertices, j):
            if good(p):
                bins[tuple(labels[edge(x, y)] for x, y in combinations(p, 2))].append(p)
        out = set()
        extensions = 0
        for tuples in bins.values():
            for p, q in product(tuples, repeat=2):
                last = q[-1]
                assert all(partners[labels[edge(p[i], p[-1])]][last] == q[i]
                           for i in range(j - 1))
                ext = p + (last,)
                assert ext not in out
                out.add(ext)
                if last not in p and all(edge(x, last) in labels for x in p):
                    assert good(ext)
                    extensions += 1
        counts.append((len(out), extensions))
    return counts


def verify_union(family, bad):
    endpoints = {}
    for y, matching in family.items():
        used = {x for pair in matching for x in pair}
        assert len(used) == 2 * len(matching)
        endpoints[y] = used
    for y, z in permutations(family, 2):
        if edge(y, z) not in bad:
            assert all(x not in endpoints[z] or w not in endpoints[z]
                       for x, w in family[y])
    # A largest independent set gives the independent-set estimate.
    k = max(i for i in range(len(family) + 1)
            if any(all(edge(y, z) not in bad for y, z in combinations(u, 2))
                   for u in combinations(family, i)))
    return k


def binary_system():
    pts = list(range(1, 8))
    blocks = [b for b in combinations(pts, 3) if b[0] ^ b[1] == b[2]]
    assert len(blocks) == 7
    assert all({x ^ z for x in pts if x != y for z in [x ^ y]} == {y}
               for y in pts)
    cases = 0
    sizes = []
    for values in product(range(2), repeat=len(blocks)):
        colors = dict(zip(blocks, values, strict=True))
        c = {e: colors[b] for b in blocks for e in combinations(b, 2)}
        assert len(c) == 21
        sails = [(y, b) for y in pts for b in blocks if y not in b
                 and all(c[edge(y, x)] == colors[b] for x in b)]
        for palette in [(0,), (1,), (0, 1)]:
            family = {}
            for y in pts:
                parts = [[x for x in pts if x != y and c[edge(x, y)] == a]
                         for a in palette]
                if not all(parts):
                    continue
                matching = {edge(u, tuple(x ^ y for x in u))
                            for u in product(*parts)}
                assert len(matching) * 2 == prod(map(len, parts))
                family[y] = matching
            if not family:
                continue
            outside = {p for p in combinations(family, 2) if c[p] not in palette}
            bad = outside | {edge(y, x) for y, b in sails for x in b}
            assert len(bad) <= len(outside) + 3 * len(sails)
            k = verify_union(family, bad)
            b = len(family)
            assert k * (b + 2 * len(outside) + 6 * len(sails)) >= b * b
            sizes.append(k)
            cases += 1
    return cases, max(sizes)


def matching_product():
    pts = list(range(8))
    labels = {e: e[0] ^ e[1] for e in combinations(pts, 2)}
    colors = {e: m.bit_length() for e, m in labels.items()}
    # Each color graph is bipartite using the corresponding binary digit.
    assert all(len({colors[e] for e in combinations(p, 2)}) > 1
               for p in combinations(pts, 3))
    family = {}
    for y in pts:
        parts = [[x for x in pts if x != y and colors[edge(x, y)] == a]
                 for a in (1, 2, 3)]
        family[y] = {((0, u), (1, tuple(labels[edge(x, y)] for x in u)))
                     for u in product(*parts)}
        assert len(family[y]) == 8
    assert verify_union(family, set()) == 8
    print("bipartite product", len(family), sum(map(len, family.values())))
    print("complete tuples", records(pts, labels))
    partial = {e: m for e, m in labels.items() if sum(e) % 5}
    print("partial tuples", records(pts, partial))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print("ordered triples in S4", nonabelian())
    print("Fano instances and largest independent set", binary_system())
    matching_product()

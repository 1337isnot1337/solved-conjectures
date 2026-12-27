"""Exact checks of the two injections in the six-sevenths Moore bound."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import prod

from check import walks


def incidence(v, diffs):
    g = {i: set() for i in range(2*v)}
    for i in range(v):
        for a in diffs:
            j = v + (i+a) % v
            g[i].add(j)
            g[j].add(i)
    return g


def short_walks(g):
    d = len(g[0])
    paths = {(x, y): [] for x in g for y in g}
    for x in g:
        assert len(g[x]) == d and x not in g[x] and all(x in g[y] for y in g[x])
        for j in range(4):
            for p in walks(g, (x,), j):
                assert len(set(p)) == len(p)
                paths[x, p[-1]].append(p)
        assert all(sum(len(p) < 4 for p in paths[x, y]) <= 1 for y in g)
    return paths


def check_triples(g, paths, e, f):
    """Compare distinct encoded sequences to a separate trace multiplication."""
    sequences = set()
    total = mass = 0
    reciprocal = [0]*4
    for (x, y), family in paths.items():
        long = [p for p in family if len(p) == 4]
        m = len(long)
        if m < 3:
            continue
        projections = [Counter() for _ in range(3)]
        for i, j, k in permutations(range(m), 3):
            a, b, c, d = long[i][1], long[j][2], long[k][1], long[i][2]
            word = (a, b, c, d)
            assert d in g[a] and g[a] & g[c] == {x} and g[b] & g[d] == {y}
            assert word not in sequences
            sequences.add(word)
            cost = Fraction(1, m-2)
            mass += cost
            reciprocal[0] += cost/m
            mult = (e[a, b], e[b, c], e[c, d])
            assert min(mult) >= 1
            total += prod(mult)
            for h, pair in enumerate(((i, j), (k, j), (k, i))):
                projections[h][pair] += cost
                reciprocal[h+1] += cost/(1+mult[h])
        for projection in projections:
            assert len(projection) == m*(m-1) and set(projection.values()) == {1}
    assert mass >= sum(v*v for v in e.values())-3*len(g)*f
    assert max(reciprocal) <= len(g)*f
    e2 = {(x, z): sum(e[x, y]*e[y, z] for y in g) for x in g for z in g}
    trace = sum(e2[x, z]*e[z, y] for x in g for y in g[x] for z in g)
    assert total <= trace
    return len(sequences), total, trace


def transport_blocks(g, paths, e, f):
    """Clip the blocks with integer arithmetic, before dividing by each weight."""
    nbd = {x: {y for y in g if e[x, y]} for x in g}
    d = len(g[0])
    bad = {x: {p[1] for y in g if len(paths[x, y]) >= 2 for p in paths[x, y]} for x in g}
    blocks = {}
    for u in g:
        assert len(bad[u]) <= 2*f
        for v in nbd[u]:
            w = e[u, v]
            matrix = {(p, q): e[p, q] for p in g[u] for q in g[v]}
            assert sum(matrix.values()) <= d*w+f
            assert all(sum(matrix[p, q] for q in g[v]) >= w for p in g[u])
            assert all(sum(matrix[p, q] for p in g[u]) >= w for q in g[v])
            for p in sorted(g[u]):
                left = w
                for q in sorted(g[v]):
                    matrix[p, q] = min(left, matrix[p, q])
                    left -= matrix[p, q]
                assert left == 0
            for q in sorted(g[v]):
                left = w
                for p in sorted(g[u]):
                    matrix[p, q] = min(left, matrix[p, q])
                    left -= matrix[p, q]
            assert sum(matrix.values()) >= d*w-f
            kept = {p: {} for p in g[u]}
            for (p, q), value in matrix.items():
                if p in bad[u] or q in bad[v] or g[q] & nbd[u] != {v}:
                    continue
                if value:
                    kept[p][q] = value
            assert all(sum(row.values()) <= w for row in kept.values())
            assert all(sum(row.get(q, 0) for row in kept.values()) <= w for q in g[v])
            assert sum(sum(row.values()) for row in kept.values()) >= (d-6*f)*w
            blocks[u, v] = kept
    return nbd, blocks


def chains(nbd, prefix, remaining):
    if not remaining:
        yield prefix
        return
    for z in nbd[prefix[-1]]:
        yield from chains(nbd, prefix+(z,), remaining-1)


def check_lifts(g, paths, e, f, length):
    nbd, blocks = transport_blocks(g, paths, e, f)
    d = len(g[0])
    used = set()
    original = lifted = 0
    for x in g:
        for v in chains(nbd, (x,), length):
            if v[-1] not in g[x]:
                continue
            pairs = list(zip(v, v[1:]))
            old = prod(e[pair] for pair in pairs)
            original += old
            states = [((p,), 1) for p in g[x] if p != v[-1]]
            for pair in pairs:
                states = [(word+(q,), value*t) for word, value in states
                          for q, t in blocks[pair][word[-1]].items()]
            subtotal = 0
            for word, value in states:
                if word[-1] == x:
                    continue
                assert word not in used
                used.add(word)
                assert paths[word[0], word[-1]] == [(word[0], x, v[-1], word[-1])]
                assert all(nbd[v[i-1]] & g[word[i]] == {v[i]} for i in range(1, len(v)))
                assert value <= prod(e[pair] for pair in zip(word, word[1:]))
                subtotal += value
            assert subtotal >= (d-6*length*f-2)*old
            lifted += subtotal
    assert (d-6*length*f-2)*original <= lifted <= len(g)*f**length
    return len(used), original, lifted


def true_example(name, g):
    paths = short_walks(g)
    e = {k: len(p)-1 for k, p in paths.items()}
    d = len(g[0])
    f = 1+d+d*(d-1)+d*(d-1)**2-len(g)
    assert min(e.values()) >= 0 and all(sum(e[x, y] for y in g) == f for x in g)
    triples, weight, trace = check_triples(g, paths, e, f)
    count, direct, lifted = check_lifts(g, paths, e, f, 3)
    assert direct == trace
    print(name, len(g), d, f, triples, weight, trace, count, lifted)


def auxiliary_example():
    # The two 41-cycles are linked by a matching. Rotations commute with adjacency.
    # Only the lifting argument is exercised here. This is not a defect matrix.
    g = {}
    for layer, step in enumerate((3, 5)):
        for i in range(41):
            x = layer*41+i
            g[x] = {layer*41+(i-step) % 41, layer*41+(i+step) % 41, (1-layer)*41+i}
    paths = short_walks(g)
    assert max(map(len, paths.values())) == 1
    weights = {1: 2, 40: 2, 8: 3, 33: 3}
    e = {(x, y): weights.get((x-y) % 41, 0) if x//41 == y//41 else 0
         for x in g for y in g}
    f = sum(weights.values())
    for x in g:
        assert sum(e[x, y] for y in g) == f
        for y in g:
            assert sum(e[p, y] for p in g[x]) == sum(e[x, q] for q in g[y])
    print("auxiliary h distinct_lifts trace lifted_weight")
    for h in (3, 4, 5):
        count, trace, lifted = check_lifts(g, paths, e, f, h)
        if h == 3:
            assert count and trace and lifted
        print("rotations", h, count, trace, lifted)


def main():
    if not __debug__:
        raise RuntimeError("This check needs Python assertions.")
    print("graph n degree f triples triple_weight trace distinct_lifts lifted_weight")
    for n in (5, 6, 7):
        true_example(f"C{n}", {i: {(i+1) % n, (i-1) % n} for i in range(n)})
    for v, diffs in ((7, {0, 1, 3}), (13, {0, 1, 3, 9}), (21, {0, 1, 4, 14, 16})):
        true_example(f"plane-{v}", incidence(v, diffs))
    auxiliary_example()


if __name__ == "__main__":
    main()

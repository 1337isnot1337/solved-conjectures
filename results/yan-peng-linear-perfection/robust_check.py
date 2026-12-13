"""Exact finite checks supporting the triple-system embedding and sampling proofs."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def weighted_graphs():
    """Enumerate all labelled 3-graphs on five vertices and all sample outcomes."""
    vertices = range(5)
    triples = list(combinations(vertices, 3))
    x = [Q(k, 15) for k in range(1, 6)]
    a = [min(Q(1), 4 * p) for p in x]
    m = sum(a)
    s2 = sum(p**2 for p in x)
    s3 = sum(p**3 for p in x)
    assert sum(x) == 1
    assert 1 / m <= sum(p**2 / b for p, b in zip(x, a)) <= s2 + Q(1, 4)

    def masses(r):
        for bits in product((0, 1), repeat=len(r)):
            yield bits, prod(b if i else 1 - b for b, i in zip(r, bits))

    samples = list(masses(a))
    assert sum(p for bits, p in samples) == 1
    assert sum(sum(bits) * p for bits, p in samples) == m
    assert sum((sum(bits) - m) ** 2 * p for bits, p in samples) <= m
    probs = [sum(p for bits, p in samples if all(bits[i] for i in e))
             for e in triples]
    assert probs == [prod(a[i] for i in e) for e in triples]
    base = [6 * prod(x[i] for i in e) for e in triples]
    assert sum(base) == 1 - 3 * s2 + 2 * s3
    beta, h = Q(1, 200), Q(1, 31)
    all_edges = list(range(len(triples)))
    for i, j in combinations(vertices, 2):
        # Precompute forward and backward variations for each possible edge.
        xx = [[x[k] + sign * h * ((k == i) - (k == j)) for k in vertices]
              for sign in (-1, 1)]
        diffs = [[6 * prod(v[k] for k in e) - z for e, z in zip(triples, base)]
                 for v in xx]
        completions = [sum(x[k] for k in e if k not in (i, j))
                       if i in e and j in e else Q(0) for e in triples]
        assert all(x[k] > h for k in vertices)
        for bits in product((0, 1), repeat=len(triples)):
            edges = [k for k in all_edges if bits[k]]
            p = sum(base[k] for k in edges)
            pij = sum(completions[k] for k in edges)
            assert sum(probs[k] for k in all_edges if not bits[k]) <= 4**3 * (1 - p) / 6
            curvature = sum(sum(d[k] for k in edges) for d in diffs)
            curvature += beta * sum(sum(u * u for u in v) - s2 for v in xx)
            assert curvature == 2 * h**2 * (2 * beta - 6 * pij)
    print("Checked all 1024 graphs on five vertices and 10240 pair variations.")


def steiner_lists():
    """XOR gives a Steiner triple system, with a common predecessor of two colors."""
    # The seven nonzero low vectors are fixed positions. Their labels coincide
    # with their positions. For both difficult color pairs allow witnesses 2 to 7.
    vertices = range(1, 16)
    seed = set(range(1, 8))
    free = set(vertices) - seed
    allowed = seed - {1}
    edges = [e for e in combinations(vertices, 3) if e[0] ^ e[1] ^ e[2] == 0]
    for pair in combinations(vertices, 2):
        assert sum(set(pair) <= set(e) for e in edges) == 1
    lists = list(combinations(sorted(free), 2))
    dist = defaultdict(Q)
    weight = defaultdict(Q)
    total, paths = 0, 0
    for z in lists:
        pool = {v for v in free if all(v ^ u in allowed for u in z)}
        assert len(pool) in (4, 6)
        xs = list(combinations(sorted(pool), 2))
        for x in xs:
            ys = list(combinations(sorted(pool - set(x)), 2))
            for y in ys:
                assert len(set(z + x + y)) == 6
                assert all(u ^ v in allowed for u in z for v in x + y)
                # Include the matching with witness 1 as a separate count.
                p = Q(1, len(lists) * len(xs) * len(ys))
                total += p
                paths += 1
                for side, pair in enumerate((z, x, y)):
                    for u in pair:
                        dist[side, u] += p
                count = sum((u ^ v) == 1 for u in x for v in y)
                assert count == sum((v ^ 1) in x for v in y)
                weight[count] += p
    assert total == 1
    assert all(dist[side, u] == Q(2, 8) for u in free for side in range(3))
    assert sum(weight.values()) == 1 and set(weight) == {0, 1, 2}
    print(f"Checked {paths} list histories on the 15-point Steiner system.")


def reserve_forests():
    """Verify the spanning forest bound for every slot graph with four slots per side."""
    possible = list(product(range(4), range(4, 8)))
    for mask in range(1 << len(possible)):
        parts = list(range(8))
        count = 0
        for i, (u, v) in enumerate(possible):
            if mask >> i & 1 and parts[u] != parts[v]:
                a, b = parts[u], parts[v]
                parts = [a if c == b else c for c in parts]
                count += 1
        assert count * count >= mask.bit_count()
    print("Checked the forest bound on 65536 bipartite slot graphs.")


if __name__ == "__main__":
    weighted_graphs()
    steiner_lists()
    reserve_forests()

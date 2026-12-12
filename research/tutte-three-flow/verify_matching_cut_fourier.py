"""Check the Fourier formula for strict matched lifts on native quartic graphs."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def components(vertices, edges):
    adjacency = {v: [] for v in vertices}
    for v, w in edges:
        if v in adjacency and w in adjacency:
            adjacency[v].append(w)
            adjacency[w].append(v)
    parts = []
    labels = {}
    for start in sorted(adjacency):
        if start in labels:
            continue
        sites = [start]
        labels[start] = len(parts)
        for v in sites:
            for w in adjacency[v]:
                if w not in labels:
                    labels[w] = len(parts)
                    sites.append(w)
        parts.append(sites)
    return parts, labels


def binary_sum(columns, bits):
    value = 0
    for j, col in enumerate(columns):
        if bits >> j & 1:
            value ^= col
    return value


def parity_vector(parts):
    return sum((len(part) % 2) << i for i, part in enumerate(parts))


def verify_partition(n, edges, pair_edges, left, right, x, y):
    color = {v: (x >> i & 1) for i, sites in enumerate(left) for v in sites}
    color.update({v: 2 + (y >> i & 1) for i, sites in enumerate(right) for v in sites})
    assert all(sum(color[v] == c for v in range(n)) % 2 for c in range(4))
    assert all(color[v] // 2 == color[w] // 2 for v, w in pair_edges)
    assert all(color[v] == color[w] or color[v] // 2 != color[w] // 2 for v, w in edges)
    physical = edges + pair_edges
    for c in range(4):
        sites = [v for v in range(n) if color[v] == c]
        for part in components(sites, physical)[0]:
            counts = [0] * 4
            shore = set(part)
            for v, w in physical:
                if (v in shore) != (w in shore):
                    counts[color[w if v in shore else v]] += 1
            assert counts[c] == 0
            assert all(counts[k] % 2 == len(part) % 2 for k in range(4) if k != c)


def native_coefficient(n, edges, pair_edges, shore, component_count):
    left, left_id = components(shore, edges)
    right, right_id = components(set(range(n)) - shore, edges)
    columns = [0] * len(right)
    rows = [0] * len(left)
    width = 0
    for a, b in edges:
        if (a in shore) == (b in shore):
            continue
        if b in shore:
            a, b = b, a
        i, j = left_id[a], right_id[b]
        columns[j] ^= 1 << i
        rows[i] ^= 1 << j
        width += 1
    u, v = parity_vector(left), parity_vector(right)
    image = [binary_sum(columns, bits) for bits in range(1 << len(columns))]
    if u not in image:
        return Fraction(0)
    transpose = [binary_sum(rows, bits) for bits in range(1 << len(rows))]
    if v not in transpose:
        return Fraction(0)
    x, y = transpose.index(v), image.index(u)
    sign = (-1) ** ((v & y).bit_count() % 2)
    if sign < 0:
        verify_partition(n, edges, pair_edges, left, right, x, y)
    rank = len(set(image)).bit_length() - 1
    return sign * Fraction(2) ** (len(left) + len(right) - component_count - rank - width // 2)


def orientation_counts(n, edges):
    # Each nontree direction is freely chosen; the tree parity equations then
    # recover every remaining direction uniquely, with all roots checked.
    tree = [[] for _ in range(n)]
    parent = list(range(n))

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    chords = []
    for i, (a, b) in enumerate(edges):
        u, v = root(a), root(b)
        if u == v:
            chords.append(i)
        else:
            parent[u] = v
            tree[a].append((b, i))
            tree[b].append((a, i))
    incoming = {}
    order = []
    for start in range(n):
        if start in incoming:
            continue
        incoming[start] = None
        sites = [start]
        for u in sites:
            for v, edge in tree[u]:
                if v not in incoming:
                    incoming[v] = (u, edge)
                    sites.append(v)
        order.extend(sites)
    counts = Counter()
    for choices in product((0, 1), repeat=len(chords)):
        outdegree = [0] * n
        for edge, bit in zip(chords, choices):
            outdegree[edges[edge][bit]] += 1
        for v in reversed(order):
            if incoming[v] is not None:
                u, _ = incoming[v]
                outdegree[v if outdegree[v] % 2 == 0 else u] += 1
        if any(k % 2 == 0 for k in outdegree):
            continue
        failed = sum((outdegree[v] == outdegree[v + 1]) << (v // 2) for v in range(0, n, 2))
        counts[failed] += 1
    return counts


def verify(n, edges, signs):
    pair_edges = [(i, i + 1) for i in range(0, n, 2)]
    parts, _ = components(range(n), edges)
    counts = orientation_counts(n, edges)
    if any(len(part) % 2 for part in parts):
        assert not counts
        return
    orientation_count = sum(counts.values())
    assert orientation_count == 2 ** (len(edges) - n + len(parts))
    total = Fraction(0)
    for mask in range(1 << len(pair_edges)):
        shore = {v for v in range(n) if mask >> (v // 2) & 1}
        observed = sum(count * (-1) ** ((outcome & mask).bit_count() % 2)
                       for outcome, count in counts.items())
        predicted = native_coefficient(n, edges, pair_edges, shore, len(parts))
        assert predicted == Fraction(observed, orientation_count)
        total += predicted
        signs[(predicted > 0) - (predicted < 0)] += 1
    assert total * orientation_count / (1 << len(pair_edges)) == counts[0]


def main():
    signs = Counter()
    rng = Random(17)
    for n in (4, 6, 8, 10, 12):
        for _ in range(24):
            edges = []
            for _ in range(4):
                sites = list(range(n))
                rng.shuffle(sites)
                edges.extend(zip(sites[::2], sites[1::2]))
            verify(n, edges, signs)
    assert signs == Counter({0: 1518, 1: 1328, -1: 130})
    print('120 quartic graphs, 2976 coefficients:', dict(sorted(signs.items())))
    verify(8, [(0, 2), (1, 3), (4, 6), (5, 7)] * 4, Counter())
    verify(6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)] * 2, Counter())
    print('Even and odd disconnected ordinary components checked.')


if __name__ == '__main__':
    main()

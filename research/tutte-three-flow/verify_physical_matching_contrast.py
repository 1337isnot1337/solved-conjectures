"""Verify the dipole contrast by native ternary-flow contractions."""

from itertools import combinations, product
from fractions import Fraction

from core_cone import chain
from tensor_sections import count, scalar
from verify_homogeneous_private_bonds import connectivity_at_least


def dipole_count(n, graph, matching, boundary):
    """Cancel the prescribed native divergences by fixed auxiliary currents."""
    augmented = list(graph)
    fixed = {}
    for edge, value in zip(matching, boundary):
        if value:
            fixed[len(augmented)] = -value
            augmented.append(edge)
    return scalar(n, augmented, fixed=fixed)


def check_five_connected(k):
    size, edges, ports = chain(k)
    _, tensor = count(size, edges, ports=ports)
    minority = [tensor[tuple(-1 if i == j else 1 for i in range(5))] for j in range(5)]
    p, q, joined = (sum(minority[:2]), sum(minority[2:4]), minority[4])
    total = p + q + joined
    x, y = 2 * size, 2 * size + 1
    both = edges + [(a + size, b + size) for a, b in edges]
    both.append((ports[4], size + ports[4]))
    for offset in (0, size):
        both.extend((v + offset, x if index < 2 else y)
                    for index, v in enumerate(ports[:4]))
    graph = both + [(x, y)]
    adjacency = {v: set() for v in range(y + 1)}
    for a, b in graph:
        assert a != b and b not in adjacency[a]
        adjacency[a].add(b)
        adjacency[b].add(a)
    assert all(len(neighbors) == 5 for neighbors in adjacency.values())
    assert connectivity_at_least(adjacency, 5)
    quotient = [(x if a == y else a, x if b == y else b) for a, b in both]
    merged = scalar(y, quotient)
    flow = scalar(y + 1, graph)
    deleted = scalar(y + 1, both)
    translated = dipole_count(y + 1, graph, [(x, y)], [1])
    assert merged == 2 * total ** 2 and flow + deleted == merged
    assert flow == 4 * (p * (q + joined) + q * joined)
    assert 2 * translated == 2 * merged - flow
    print(f"{y + 1} sites, edge connectivity 5: F(G)/F(G/e) = {Fraction(flow, merged)}")


def check_all_boundaries(r):
    n = 4 * r + 2
    u, v = n - 2, n - 1
    cells = []
    matching = []
    for i in range(r):
        a, b, c, d = range(4 * i, 4 * i + 4)
        cells.extend(combinations((a, b, c, d), 2))
        cells.extend((site, hub) for site in (a, b) for hub in (u, v))
        matching.append((a, b))
    graph = cells + [(u, v)]
    residual = [edge for edge in graph if edge not in matching]
    quotient = [(u if a == v else a, u if b == v else b) for a, b in cells]
    for b in product((0, -1, 1), repeat=r):
        k = sum(value != 0 for value in b)
        g = dipole_count(n - 1, quotient, matching, b)
        f = dipole_count(n, graph, matching, b)
        h = dipole_count(n, residual, matching, b)
        assert g == 4 ** (r - k) * 10 ** k
        assert 3 * f == 2 * (g - 4 ** r)
        assert 3 * h == 2 * (8 ** (r - k) * 2 ** k - 2 ** r)
    for mask in range(1, 1 << (n - 1)):
        width = sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in residual)
        if width <= 3:
            bank = {i for i in range(n) if mask >> i & 1}
            if len(bank) > n // 2:
                bank = set(range(n)) - bank
            assert width == 3 and len(bank) == 1
            vertex = bank.pop()
            assert vertex < u and vertex % 4 in (2, 3)
    print(f"rank {r}: all {3 ** r} dipoles agree on all three graph evaluations")


if __name__ == "__main__":
    for depth in (1, 2):
        check_five_connected(depth)
    for rank in (2, 3):
        check_all_boundaries(rank)

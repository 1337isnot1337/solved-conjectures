"""Check the signature Fourier coefficients and the Euler-tour counting inequality."""

from collections import Counter
from itertools import combinations, product
from math import comb


def signed_orientations(incidences, heads, signature, edge_count):
    """Directly count currents with zero divergence at every vertex."""
    reference = [
        incidence ^ head ^ (head & signature)
        for incidence, head in zip(incidences, heads)
    ]
    return sum(
        all(((flips ^ outward) & incidence).bit_count() in (1, 4)
            for outward, incidence in zip(reference, incidences))
        for flips in range(1 << edge_count)
    )


def single_tours(edges, incidences, support):
    """Count edge sequences using a whole support from a fixed oriented first edge."""
    first = support & -support
    start, second = edges[first.bit_length() - 1]

    def continuations(vertex, unused):
        if not unused:
            return int(vertex == start)
        choices = incidences[vertex] & unused
        count = 0
        while choices:
            edge = choices & -choices
            u, v = edges[edge.bit_length() - 1]
            count += continuations(vertex ^ u ^ v, unused ^ edge)
            choices ^= edge
        return count

    return continuations(second, support ^ first)


def verify_graph(n, edges, girth):
    incidences = [0] * n
    heads = [0] * n
    for index, (u, v) in enumerate(edges):
        incidences[u] |= 1 << index
        incidences[v] |= 1 << index
        heads[v] |= 1 << index
    assert all(incidence.bit_count() == 5 for incidence in incidences)

    cuts = {0}
    for star in incidences:
        cuts |= {cut ^ star for cut in cuts}
    m = len(edges)
    classes = [min(signature ^ cut for cut in cuts) for signature in range(1 << m)]
    choices = [[1 << i for i in range(m) if star & (1 << i)] for star in incidences]
    counts = Counter()
    for marked in product(*choices):
        signature = (1 << m) - 1
        for edge in marked:
            signature ^= edge
        counts[classes[signature]] += 2

    representatives = sorted(set(classes))
    for signature in {0, representatives[1], representatives[-1], representatives[len(representatives) // 2]}:
        assert signed_orientations(incidences, heads, signature, m) == counts[signature]
    even_count = 0
    connected_count = 0
    for support in range(1 << m):
        degrees = [(support & star).bit_count() for star in incidences]
        if any(degree % 2 for degree in degrees):
            continue
        even_count += 1
        coefficient = sum(
            (-count if (signature & support).bit_count() % 2 else count)
            for signature, count in counts.items()
        )
        a, b = degrees.count(2), degrees.count(4)
        assert coefficient == 2 * 5 ** degrees.count(0) * (-1) ** a * (-3) ** b
        if support:
            tours = single_tours(edges, incidences, support)
            if tours:
                connected_count += 1
                radius = min(b, support.bit_count() // girth)
                ball = sum(comb(b, j) * 2 ** j for j in range(radius + 1))
                assert tours * ball >= 3 ** b
    assert even_count == len(representatives)
    assert sum(counts.values()) == 2 * 5 ** n
    print(f'{n} vertices, {m} edges: {even_count} signatures, '
          f'{connected_count} connected even supports, {counts[0]} ordinary flows')


if __name__ == '__main__':
    verify_graph(2, [(0, 1)] * 5, 2)
    tetrahedron = list(combinations(range(4), 2))
    verify_graph(4, tetrahedron + [(0, 1), (1, 2), (2, 3), (0, 3)], 2)
    verify_graph(6, list(combinations(range(6), 2)), 3)

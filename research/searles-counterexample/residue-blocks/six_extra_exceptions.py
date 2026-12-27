"""Check whether a six-extra parity exception fits the residue-formula range."""

from fractions import Fraction
from functools import cache

from residue_chambers import evaluate, interior_planes, intersection, rank_reaches, simplex
from residue_flips import residue_orbits

EXCEPTIONS = (
    (18, 35, 73, 96, 143, 192, 402),
    (173, 201, 228, 264, 282, 301, 630),
)


def chamber_vertices(sample):
    """Clip to the closure of the one strict chamber containing sample."""
    dimension = len(sample) - 1
    vertices, facets = simplex(dimension)
    planes = (*facets, *interior_planes(vertices))

    @cache
    def is_edge(mask):
        return mask.bit_count() >= dimension - 1 and rank_reaches(
            (plane[:-1] for i, plane in enumerate(planes) if mask & (1 << i)),
            dimension - 1,
        )

    cell = {
        vertex: sum(1 << i for i, plane in enumerate(facets) if evaluate(plane, vertex) == 0)
        for vertex in vertices
    }
    for i, plane in enumerate(planes[len(facets):], start=len(facets)):
        side = evaluate(plane, sample)
        assert side != 0
        side = 1 if side > 0 else -1
        keep, discard, boundary = [], [], {}
        for vertex, support in cell.items():
            value = side * evaluate(plane, vertex)
            if value > 0:
                keep.append((vertex, support, value))
            elif value < 0:
                discard.append((vertex, support, value))
            else:
                boundary[vertex] = support | (1 << i)
        if not discard:
            continue
        assert keep
        for left, left_support, left_value in keep:
            for right, right_support, right_value in discard:
                common = left_support & right_support
                if is_edge(common):
                    vertex = intersection(left, right, left_value, right_value)
                    boundary[vertex] = boundary.get(vertex, 0) | common | (1 << i)
        cell = {**boundary, **{vertex: support for vertex, support, _ in keep}}
    return tuple(cell)


def verify(sample):
    dimension = len(sample) - 1
    assert dimension == 6
    arcs = residue_orbits(sample[-1], sample[:-1])
    assert len(arcs) == 18
    vertices = chamber_vertices(sample)
    exceptions = 0
    for parity in range(1 << dimension):
        odd = sum((d + ((a | b) & parity).bit_count()) % 2 for a, b, d in arcs)
        if len(arcs) + odd <= 34:
            continue
        assert odd == 17
        exceptions += 1
        minimum_total = min(
            Fraction(sum(v[-1] - x if parity & (1 << i) else x
                         for i, x in enumerate(v[:-1])), v[-1])
            for v in vertices
        )
        print(f"Parities {parity:06b}: {len(vertices)} vertices, minimum total {minimum_total}")
        # Six extras have min_weight <= total/6. Hence 2*total-min_weight
        # is at least (11/6)*total, and the residue-formula range needs <= 4.
        assert minimum_total > Fraction(24, 11)
    assert exceptions


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run the certificate with assertions enabled")
    for sample in EXCEPTIONS:
        verify(sample)

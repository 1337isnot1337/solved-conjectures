"""Certify residue bounds by exact rational chamber enumeration."""

import argparse
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import ceil, floor, gcd, lcm

from binary_blocks import fib
from residue_flips import residue_orbits


def simplex(dimension):
    vertices = tuple(
        (0,) * i + (1,) * (dimension - i) + (2,) for i in range(dimension)
    ) + ((0,) * dimension + (1,),)
    first = (1,) + (0,) * dimension
    last = (0,) * (dimension - 1) + (2, -1)
    middle = tuple(
        (0,) * i + (1, -1) + (0,) * (dimension - i - 1)
        for i in range(dimension - 1)
    )
    return vertices, (first, *middle, last)


def evaluate(plane, vertex):
    return sum(a * b for a, b in zip(plane, vertex))


def interior_planes(vertices):
    """Yield all residue walls that meet the interior of the sorted simplex."""
    for normal in product((-1, 0, 1), repeat=len(vertices) - 1):
        if next((a for a in normal if a), 0) != 1:
            continue
        values = [Fraction(evaluate((*normal, 0), vertex), vertex[-1]) for vertex in vertices]
        for constant in range(floor(min(values)) + 1, ceil(max(values))):
            yield (*normal, -constant)


def rank_reaches(rows, rank):
    basis = []
    for row in rows:
        for pivot, previous in basis:
            if row[pivot]:
                row = tuple(previous[pivot] * x - row[pivot] * y for x, y in zip(row, previous))
                divisor = gcd(*row)
                if divisor:
                    row = tuple(x // divisor for x in row)
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is not None:
            basis.append((pivot, row))
            if len(basis) == rank:
                return True
    return False


def intersection(left, right, left_value, right_value):
    full = tuple(left_value * b - right_value * a for a, b in zip(left, right))
    divisor = gcd(*full)
    return tuple(value // divisor for value in full)


def chamber_samples(dimension):
    vertices, facets = simplex(dimension)
    yield from polytope_samples(vertices, facets, interior_planes(vertices))


def polytope_samples(vertices, facets, cuts):
    """Yield an exact interior sample in every chamber of a cut simplex."""
    dimension = len(vertices[0]) - 1
    planes = (*facets, *cuts)

    @cache
    def edge_support(mask):
        rank = dimension - 1
        return mask.bit_count() >= rank and rank_reaches(
            (plane[:dimension] for i, plane in enumerate(planes) if mask & (1 << i)),
            rank,
        )

    cells = [{
        vertex: sum(1 << i for i, plane in enumerate(facets)
                    if evaluate(plane, vertex) == 0)
        for vertex in vertices
    }]
    for i, plane in enumerate(planes[len(facets):], start=len(facets)):
        next_cells = []
        for cell in cells:
            positive, negative, zero = [], [], {}
            for vertex, support in cell.items():
                value = evaluate(plane, vertex)
                if value > 0:
                    positive.append((vertex, support, value))
                elif value < 0:
                    negative.append((vertex, support, value))
                else:
                    zero[vertex] = support | (1 << i)
            if not positive or not negative:
                next_cells.append(cell)
                continue
            for left, left_support, left_value in positive:
                for right, right_support, right_value in negative:
                    common = left_support & right_support
                    if edge_support(common):
                        crossing = intersection(left, right, left_value, right_value)
                        zero[crossing] = zero.get(crossing, 0) | common | (1 << i)
            next_cells.append({**zero, **{vertex: support for vertex, support, _ in positive}})
            next_cells.append({**zero, **{vertex: support for vertex, support, _ in negative}})
        cells = next_cells

    for cell in cells:
        denominator = lcm(*(vertex[-1] for vertex in cell))
        numerators = tuple(sum(vertex[i] * (denominator // vertex[-1]) for vertex in cell)
                           for i in range(dimension))
        yield denominator * len(cell), numerators


def certify(dimension):
    counts = Counter()
    seen = set()
    planes = tuple(interior_planes(simplex(dimension)[0]))
    maximum_odd = Counter()
    smallest_block = 0, None
    parity_exceptions = []
    for scale, extras in chamber_samples(dimension):
        assert 0 < extras[0] and 2 * extras[-1] < scale
        assert all(a < b for a, b in zip(extras, extras[1:]))
        signs = tuple(evaluate(plane, (*extras, scale)) for plane in planes)
        assert all(signs)
        chamber = tuple(value > 0 for value in signs)
        assert chamber not in seen
        seen.add(chamber)
        arcs = residue_orbits(scale, extras)
        count = len(arcs)
        counts[count] += 1
        if sum(extras) < scale and count > smallest_block[0]:
            smallest_block = count, (scale, extras)
        largest_odd = 0
        for parity in range(1 << dimension):
            odd = sum((shift + ((a | b) & parity).bit_count()) % 2 for a, b, shift in arcs)
            largest_odd = max(largest_odd, odd)
        maximum_odd[count] = max(maximum_odd[count], largest_odd)
        assert count <= fib(dimension + 2), (dimension, extras, scale, count)
        if dimension == 6:
            assert 2 * count + largest_odd <= 55
            assert 3 * count + 2 * largest_odd <= 89
            if count + largest_odd > 34:
                parity_exceptions.append((scale, extras))
        else:
            assert count + largest_odd <= fib(dimension + 3)
    if dimension == 6:
        assert len(seen) == 10949775 and len(parity_exceptions) == 2
        print(f"Six-extra parity exceptions: {parity_exceptions}")
    print(f"Chambers by orbit count: {dict(sorted(counts.items()))}")
    print(f"Maximum odd shifts by orbit count: {dict(sorted(maximum_odd.items()))}")
    print(f"Maximum for one binary weight, with witness: {smallest_block}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run the certificate with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("extras", type=int, choices=(3, 4, 5, 6))
    certify(parser.parse_args().extras)

"""Exact finite step for WEIGHT-60.md. Python 3.10+, standard library only."""

from itertools import combinations
from math import gcd


def ball(graph, start, radius):
    """Bit mask for distance at most radius in a partial graph."""
    seen = 1 << start
    for _ in range(radius):
        pending = seen
        while pending:
            bit = pending & -pending
            seen |= graph[bit.bit_length() - 1]
            pending -= bit
    return seen


def completions(girth):
    """Connected cubic graphs of order 16 with a marked shortest cycle, up to relabeling.

    Repetitions are harmless. Introduce new vertices consecutively at their
    first edge to a processed vertex. Every edge is installed at both ends.
    """
    graph = [0] * 16
    for i in range(girth):
        graph[i] = (1 << ((i + 1) % girth)) | (1 << ((i - 1) % girth))

    def visit(i, n):
        while i < n and graph[i].bit_count() == 3:
            i += 1
        if i == n:
            if n == 16:
                yield tuple(graph)
            return

        need = 3 - graph[i].bit_count()
        assert need in (1, 2)
        near = ball(graph, i, girth - 2)
        possible = [j for j in range(i + 1, n)
                    if not (near >> j & 1) and graph[j].bit_count() < 3]
        for count in range(max(0, n + need - 16), need + 1):
            for old in combinations(possible, count):
                if count == 2 and ball(graph, old[0], girth - 3) >> old[1] & 1:
                    continue
                end = n + need - count
                neighbors = (*old, *range(n, end))
                for j in neighbors:
                    graph[i] |= 1 << j
                    graph[j] |= 1 << i
                yield from visit(i + 1, end)
                for j in neighbors:
                    graph[i] ^= 1 << j
                    graph[j] ^= 1 << i

    yield from visit(0, girth)


def binary_rank(graph):
    basis = {}
    for row in graph:
        while row:
            lead = row.bit_length()
            if lead not in basis:
                basis[lead] = row
                break
            row ^= basis[lead]
    return len(basis)


def two_space(graph):
    """Return an integral basis over Q for eigenvalue 2, or None on a failed PSD test.

    The trailing block stays a positive row scaling of the symmetric Schur
    complement. A zero pivot is legal only if the residual row is zero.
    """
    rows = [[1 + 2 * (i == j) - (graph[i] >> j & 1) for j in range(16)]
            for i in range(16)]
    free = []
    for i, row in enumerate(rows):
        pivot = row[i]
        if pivot < 0 or (pivot == 0 and any(row)):
            return None
        if pivot == 0:
            free.append(i)
            continue
        for j in range(i + 1, 16):
            other = rows[j]
            if other[i]:
                new = [pivot * x - other[i] * y for x, y in zip(other, row)]
                scale = gcd(*new) or 1
                rows[j] = [x // scale for x in new]

    basis = []
    for index in free:
        vector = [0] * 16
        vector[index] = 1
        for i in reversed(range(index)):
            if rows[i][i]:
                value = -sum(x * y for x, y in zip(rows[i], vector))
                vector = [x * rows[i][i] for x in vector]
                vector[i] = value
                scale = gcd(*vector)
                vector = [x // scale for x in vector]
        assert vector[index] and all(
            2 * vector[i] == sum(vector[j] for j in range(16) if row >> j & 1)
            for i, row in enumerate(graph))
        basis.append(vector)
    return basis


def uncovered(graph, basis):
    edges = [(i, j) for i, j in combinations(range(16), 2) if graph[i] >> j & 1]
    required = {(e, f) for e, f in combinations(edges, 2)
                if set(e).isdisjoint(f)
                and sum(graph[i] >> j & 1 for i in e for j in f) < 2}
    for matching in combinations(edges, 4):
        vertices = set().union(*matching)
        if len(vertices) == 8 and all(sum(v[i] for i in vertices) == 0 for v in basis):
            required.difference_update(combinations(matching, 2))
    return required


def check(girth):
    total = low_rank = spectral = 0
    minimum = None
    for graph in completions(girth):
        total += 1
        if binary_rank(graph) > 12:
            continue
        low_rank += 1
        basis = two_space(graph)
        if basis is None:
            continue
        spectral += 1
        missed = len(uncovered(graph, basis))
        if not missed:
            raise AssertionError(("unexcluded cubic graph", graph))
        minimum = missed if minimum is None else min(minimum, missed)
    return total, low_rank, spectral, minimum


if __name__ == "__main__":
    for g, expected in [(4, (48293, 2208, 136, 60)),
                        (5, (3863, 106, 106, 4)),
                        (6, (5, 0, 0, None))]:
        counts = check(g)
        print("girth", g, "generated, low rank, PSD, least missing", counts)
        assert counts == expected

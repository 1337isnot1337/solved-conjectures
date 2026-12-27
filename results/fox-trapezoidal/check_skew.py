"""Exact forest and determinant comparisons for the skew response on a face."""

from collections import Counter
from itertools import combinations


def determinant(matrix):
    """Fraction-free elimination. Return one for the empty matrix."""
    size = len(matrix)
    if not size:
        return 1
    a = [row[:] for row in matrix]
    sign = last = 1
    for k in range(size - 1):
        pivot = next((i for i in range(k, size) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[pivot], a[k] = a[k], a[pivot]
            sign = -sign
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                a[i][j] = (a[k][k] * a[i][j] - a[k][j] * a[i][k]) // last
        last = a[k][k]
    return sign * a[-1][-1]


def direct_skew(n, edges, marks, x):
    """Compute the response from cofactors at X=x and Y=1, grounding n-1."""
    matrix = [[0] * n for _ in range(n)]
    for u, v in edges:
        matrix[u][u] += x
        matrix[u][v] -= x
        matrix[v][v] += 1
        matrix[v][u] -= 1
    out = [[0] * n for _ in range(n)]
    for u, v in combinations(range(n-1), 2):
        def adj(i, j):
            return (-1)**(i+j) * determinant([
                [matrix[r][c] for c in range(n-1) if c != i]
                for r in range(n-1) if r != j
            ])
        out[u][v] = adj(u, v) - adj(v, u)
        out[v][u] = -out[u][v]
    gaps = list(zip(marks, marks[1:] + marks[:1]))
    return [[out[a][c] - out[b][c] - out[a][d] + out[b][d]
             for c, d in gaps] for a, b in gaps]


def three_forests(n, edges, marks):
    """Index three-component forests by boundary switches and agreeing arcs."""
    counts = Counter()
    for forest in combinations(edges, n-3):
        parts = list(range(n))
        for a, b in forest:
            u, v = parts[a], parts[b]
            if u == v:
                break
            parts = [u if x == v else x for x in parts]
        else:
            labels = [parts[u] for u in marks]
            if len(set(labels)) != 3:
                continue
            flux = Counter()
            for u, v in edges:
                flux[parts[u], parts[v]] += 1
                flux[parts[v], parts[u]] -= 1
            cuts = [i for i, a in enumerate(labels) if a != labels[(i+1) % len(labels)]]
            if len(cuts) != 3:
                if any(flux.values()):
                    raise AssertionError("nonzero flux without three intervals")
                continue
            i, j, k = cuts
            current = flux[labels[0], labels[j]]
            if current not in (0, 1):
                raise AssertionError(("flux", current, labels))
            roots = [marks[0], marks[j], marks[j+1]]
            reached = set(roots)
            forward = 0
            for u in roots:
                for a, b in forest:
                    if a == u or b == u:
                        v = b if a == u else a
                        if v not in reached:
                            forward += int(b == u)
                            roots.append(v)
                            reached.add(v)
            if len(reached) != n:
                raise AssertionError("missing component")
            counts[i, j, k, current, forward] += 1
    return counts


def check(edges, marks):
    n = max(max(edge) for edge in edges) + 1
    m = len(marks)
    forests = three_forests(n, edges, marks)
    # The skew matrix has degree at most n-2. Test n-1 distinct integers.
    for x in range(1, n):
        formula = [[0] * m for _ in range(m)]
        for (i, j, k, flux, power), multiplicity in forests.items():
            value = (x-1) * flux * x**power * multiplicity
            for a, b in ((i, j), (j, k), (k, i)):
                formula[a][b] += value
                formula[b][a] -= value
        if direct_skew(n, edges, marks, x) != formula:
            raise AssertionError((edges, marks, x, formula))
    return sum(forests.values()), n-1


def cycle(points):
    return list(zip(points, points[1:] + points[:1]))


def triangle_grid(side):
    points = [(i, j) for i in range(side+1) for j in range(side+1-i)]
    edges = []
    for u, (i, j) in enumerate(points):
        if i+j < side:
            edges.extend(cycle([u, points.index((i+1, j)), points.index((i, j+1))]))
    boundary = [(i, 0) for i in range(side)]
    boundary += [(side-i, i) for i in range(side)]
    boundary += [(0, side-i) for i in range(side)]
    return edges, [points.index(v) for v in boundary]


def examples():
    for n in range(3, 10):
        yield cycle(list(range(n))), list(range(n))
        yield cycle(list(range(n))), [0, 1, n-1]
    # Two directed triangles with a common vertex and two outer occurrences of it.
    edges = cycle([0, 1, 2]) + cycle([0, 3, 4])
    yield edges, [0, 1, 2, 0, 3, 4]
    yield edges, [1, 2, 0, 3, 4, 0]
    # An octahedron. Opposite pairs are (0,3), (1,4), (2,5).
    yield cycle([0, 1, 5]) + cycle([0, 4, 2]) + cycle([3, 1, 2]) + cycle([3, 4, 5]), [0, 1, 2]
    for side in (2, 3):
        edges, boundary = triangle_grid(side)
        yield edges, boundary
        yield edges, boundary[::side]
        yield edges, boundary[1:] + [boundary[0]]
        yield edges, boundary[::2]


if __name__ == "__main__":
    maps = evaluations = separated = 0
    for graph, face in examples():
        count, tests = check(graph, face)
        maps += 1
        separated += count
        evaluations += tests
    print(maps, "marked maps,", separated, "separating forests,", evaluations, "matrix checks")

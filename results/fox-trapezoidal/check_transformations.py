"""Compare complementary trees, face couplings and the auxiliary digraphs."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_first import agree, samples, signed_map
from check_skew import cycle, determinant, triangle_grid


VALUES = ((1, 1, 1, 1), (1, 3, 2, 5), (4, 2, 5, 3), (3, 4, 7, 2))


def laplacian(n, arcs):
    matrix = [[0] * n for _ in range(n)]
    for u, v, weight in arcs:
        matrix[u][u] += weight
        matrix[u][v] -= weight
    return matrix


def weighted(edges, x, y):
    for u, v in edges:
        yield u, v, x
        yield v, u, y


def grounded(matrix, root):
    return [[x for j, x in enumerate(row) if j != root]
            for i, row in enumerate(matrix) if i != root]


def pairs(data):
    """Use undirected primal trees and orient both trees by breadth first search."""
    n, m, primal, dual, pos, (root, face) = data
    neg = [not f for f in pos]
    counts = Counter()
    all_ids = set(range(len(primal)))
    for tree in combinations(range(len(primal)), n-1):
        a = agree(n, primal, tree, pos, root)
        if a is not None:
            b = agree(m, dual, all_ids.difference(tree), neg, face)
            if b is None:
                raise AssertionError("dual complement disconnected")
            counts[a + b] += 1
    return counts


def subdivide(data, counts):
    n, m, primal, dual, pos, (_, face) = data
    active = Counter(e for e, flag in zip(primal, pos) if flag)
    symmetric = all(active[u, v] == active[v, u] for u, v in active)
    total = sum(pos)
    different = False
    for x, y, z, w in VALUES:
        arcs = []
        index = m
        for (u, v), flag in zip(dual, pos):
            if flag:
                arcs.extend(weighted([(u, index)], 2*x, 2*x))
                arcs.extend(weighted([(index, v)], 2*y, 2*y))
                index += 1
            else:
                arcs.extend(weighted([(u, v)], z, w))
        # Reverse all arcs to count trees directed away from the dual root.
        matrix = laplacian(index, ((v, u, h) for u, v, h in arcs))
        actual = determinant(grounded(matrix, face))
        averaged = sum(mult * (4*x*y)**(total-a-b) * (2*x+2*y)**(a+b)
                       * z**c * w**d for (a, b, c, d), mult in counts.items())
        original = sum(mult * 4**total * x**(total-a) * y**(total-b) * z**c * w**d
                       for (a, b, c, d), mult in counts.items())
        if actual != averaged or (symmetric and actual != original):
            raise AssertionError((actual, averaged, original, data))
        different |= actual != original
    return symmetric, different


def partitions(n):
    if n == 1:
        yield (0,)
    else:
        for initial in partitions(n-1):
            for value in range(max(initial)+2):
                yield initial + (value,)


def merged(counts, total):
    comparisons = 0
    for partition in partitions(4):
        size = max(partition)+1
        for factors in ((1, 1, 1, 1), (2, 3, 5, 7)):
            coeff = Counter()
            for (a, b, c, d), mult in counts.items():
                point = [0] * size
                for j, k, weight in zip(partition, (total-a, total-b, c, d), factors):
                    point[j] += k
                    mult *= weight**k
                coeff[tuple(point)] += mult
            for i, j in combinations(range(size), 2):
                lines = {}
                for point, value in coeff.items():
                    fixed = tuple(v for k, v in enumerate(point) if k != i and k != j)
                    lines.setdefault(fixed, {})[point[i]] = value
                for line in lines.values():
                    if len(line) != max(line)-min(line)+1:
                        raise AssertionError(("hole", partition, factors, line))
                    for k in range(min(line)+1, max(line)):
                        if line[k]**2 < line[k-1]*line[k+1]:
                            raise AssertionError((partition, factors, line))
                        comparisons += 1
    return comparisons


def signed_examples():
    for data, _ in samples():
        yield data
    # A bridge and its dual loop, then a triangle with a pendant bridge.
    yield signed_map([[1], [0]], {0}, lambda u, v: 1)
    yield signed_map([[1, 2, 3], [2, 0], [0, 1], [0]], {3}, lambda u, v: 1)
    for n in (4, 5, 6):
        rotation = [[(i-1) % n, (i+1) % n, n] for i in range(n)] + [list(range(n))]
        yield signed_map(rotation, {n}, lambda u, v: 2 if v != n else 1)
        yield signed_map(rotation, {n}, lambda u, v: 1)


def check_subdivisions():
    cases = symmetric = comparisons = mismatches = total = 0
    for data in signed_examples():
        n, m, primal, dual, pos, roots = data
        swapped = (m, n, dual, primal, [not flag for flag in pos], roots[::-1])
        counts = pairs(data)
        transposed = {k[2:]+k[:2]: v for k, v in counts.items()}
        total += sum(counts.values())
        for oriented, table in ((data, counts), (swapped, transposed)):
            fixed, different = subdivide(oriented, table)
            cases += 1
            mismatches += int(different)
            symmetric += int(fixed)
            if fixed:
                comparisons += merged(table, sum(oriented[4]))
    if not mismatches or not symmetric:
        raise AssertionError("expected both symmetry and a genuine averaging effect")
    print(total, "tree pairs,", cases * len(VALUES), "subdivision evaluations,",
          symmetric, "symmetric cases,", mismatches, "changed by averaging,",
          comparisons, "merged comparisons")


def face_maps():
    """Return the directed black walks, the marked white walk and other white walks."""
    for size in (1, 2, 3, 6):
        walk = list(range(size))
        yield [walk], walk, []
    yield [[0, 1, 2], [0, 3, 4]], [0, 1, 2, 0, 3, 4], []
    for size in (2, 3, 4):
        edges, boundary = triangle_grid(size)
        pts = [(i, j) for i in range(size+1) for j in range(size+1-i)]
        black = [[edges[i+k][0] for k in range(3)] for i in range(0, len(edges), 3)]
        white = [[pts.index((i+1, j)), pts.index((i, j+1)), pts.index((i+1, j+1))]
                 for i, j in pts if i+j+2 <= size]
        yield black, boundary, white
        yield black, white[0], [boundary] + white[1:]


def check_shift(black, boundary, white, labels, edges, values):
    x, y, z, w = values
    arcs = [edge for walk in black for edge in cycle(walk)]
    n = 1 + max(max(e) for e in arcs)
    m = 1 + max(max(e) for e in edges)
    # Use the original vertices and the signed coupling directly.
    a = grounded(laplacian(n, weighted(arcs, x+y, y)), n-1)
    b = grounded(laplacian(m, weighted(edges, z, w)), m-1)
    coupling = [[0] * m for _ in range(n)]
    for (u, v), j in zip(cycle(boundary), labels):
        coupling[u][j] += 1
        coupling[v][j] -= 1
    block = [row + coupling[i][:-1] for i, row in enumerate(a)]
    block += [[-x*y*row[j] for row in coupling[:-1]] + b[j] for j in range(m-1)]
    expected = (x*y)**len(white) * x**len(black) * determinant(block)

    # Build the slot graph independently. Examples use distinct ordered edges.
    assigned = dict(zip(cycle(boundary), labels))
    for j, walk in enumerate(white):
        assigned.update({uv: m+j for uv in cycle(walk)})
    if Counter(assigned.keys()) != Counter(arcs):
        raise AssertionError("face walks")
    network = list(weighted(edges, z, w))
    index = m + len(white)
    for walk in black:
        nodes = list(range(index, index + len(walk)))
        index += len(walk)
        for u, v in cycle(nodes):
            network.append((v, u, y))
        for node, uv in zip(nodes, cycle(walk)):
            network.extend(weighted([(node, assigned[uv])], x, x))
    actual = determinant(grounded(laplacian(index, network), m-1))
    if actual != expected:
        raise AssertionError((black, boundary, labels, values, actual, expected))


def check_translations():
    cases = 0
    for black, boundary, white in face_maps():
        for pattern in ((0,), (0, 1, 2), (2, 0, 0, 1, 3, 1)):
            labels = [pattern[j % len(pattern)] for j in range(len(boundary))]
            for direction in (-1, 1):
                edges = cycle(list(range(4))[::direction]) + cycle([0, 2, 3][::direction])
                for values in VALUES:
                    check_shift(black, boundary, white, labels, edges, values)
                    cases += 1
    print(cases, "translated block versus slot graph evaluations")



def check_diagonals():
    """Extract the first layer directly from wheels, without matrix identities."""
    maps = inequalities = sequences = 0
    for gaps, bundles in (
        ((1, 1), (2, 3)),
        ((1, 3, 1), (3, 1, 2)),
        ((1, 1, 1, 1), (1, 1, 1, 1)),
        ((1, 2, 2, 1), (2, 1, 1, 3)),
        ((1, 2, 1, 1, 1), (1, 1, 1, 1, 1)),
        ((2, 1, 1, 1, 1), (1, 1, 1, 1, 2)),
        ((1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1)),
    ):
        p, q = sum(gaps), sum(bundles)
        marks = {sum(gaps[:i]): bundles[i] for i in range(len(gaps))}
        rotation = [[(i-1) % p, (i+1) % p] + ([p] if i in marks else [])
                    for i in range(p)] + [list(marks)]
        # Use two parallel edges for a rim of length two.
        if p == 2:
            rotation = [[1, 2], [2, 0], [0, 1]]
        data = signed_map(rotation, {p}, lambda u, v: marks[u] if v == p else 1+(p == 2))
        table = Counter()
        for (a, b, c, d), num in pairs(data).items():
            if a+b == p-2:
                if c+d != q-2:
                    raise AssertionError("wrong bidegree")
                table[b+1, d+1] += num
        maps += 1
        for i in range(1, p):
            for j in range(1, q):
                x = table[i, j]
                if not x or x != table[p-i, q-j]:
                    raise AssertionError(("support or reflection", table))
                if 2*x < max(table[i+1, j]+table[i-1, j], table[i, j-1]+table[i, j+1]):
                    raise AssertionError(("concavity", table))
                inequalities += 2
        for reflect in (False, True):
            sums = [sum(table[i, q-s+i if reflect else s-i] for i in range(1, p))
                    for s in range(2, p+q-1)]
            increasing = True
            for i in range(1, (len(sums)+1)//2):
                diff = sums[i]-sums[i-1]
                if diff < 0 or diff and not increasing:
                    raise AssertionError(("plateau", sums))
                increasing &= diff != 0
            sequences += 1
    print(maps, "wheels,", inequalities, "ordinary concavity checks,", sequences, "diagonals")


if __name__ == "__main__":
    check_subdivisions()
    check_translations()
    check_diagonals()

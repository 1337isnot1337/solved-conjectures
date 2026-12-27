"""Exact fixed-color sign tables and first-layer power inequalities."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_first import forest_rank, samples
from check_skew import determinant
from check_transformations import pairs


def table(colors, base):
    """Use Cramer's rule for a generic target, checking genericity as we go."""
    n = len(colors[0][0])
    target = [base**j for j in range(n)]
    vectors = [(c, list(v)) for c, color in enumerate(colors) for v in color]
    for block in colors:
        if any(map(sum, zip(*block))):
            raise AssertionError("unbalanced color")
    result = Counter()
    for choice in combinations(vectors, n):
        indices, rows = zip(*choice)
        det = determinant(list(rows))
        if not det:
            continue
        r, i = [0]*len(colors), [0]*len(colors)
        for k, c in enumerate(indices):
            replace = list(rows)
            replace[k] = target
            num = determinant(replace)
            if not num:
                raise AssertionError("nongeneric target")
            r[c] += 1
            i[c] += int(num*det > 0)
        result[tuple(r), tuple(i)] += abs(det)
    return result


def basis_examples():
    yield [[(1, 0), (0, 1), (-1, -1)], [(1, 1), (-1, -1)]]
    yield [[(1, 0), (-1, 0)], [(0, 1), (0, -1)], [(0, 0)]]
    yield [[(1, 2), (3, -1), (-3, 2), (-1, -3)],
           [(1, 0), (0, 2), (-1, -1), (0, -1)]]
    for n in (3, 4, 5):
        block = [tuple(int(i == j) for i in range(n)) for j in range(n)]
        block.append((-1,)*n)
        other = [tuple(((i+1)*(j+2)+i*i+2*j) % 5-2 for i in range(n))
                 for j in range(n+1)]
        other.append(tuple(-sum(col) for col in zip(*other)))
        yield [block, other]
        u = tuple(range(n))
        yield [block, other, [u, tuple(-t for t in u)]]


def adjust(values, *changes):
    values = list(values)
    for index, change in changes:
        values[index] += change
    return tuple(values)


def check_row(row, ell):
    tests = 0
    for i, v in enumerate(row):
        lo, hi = row[i-1] if i else 0, row[i+1] if i+1 < len(row) else 0
        if not v or (ell == 0 and v != row[0]):
            raise AssertionError(("support", row, ell))
        if (ell+1)*v*v < v*(lo+hi)+(ell-1)*lo*hi:
            raise AssertionError(("row", row, ell, i))
        tests += 1
    return tests


def check_basis():
    tested = entries = exchanges = rows = 0
    for blocks in basis_examples():
        data = table(blocks, 10007)
        if data != table(blocks, -10009):
            raise AssertionError("dependence on target")
        tested += 1
        entries += len(data)
        for r, i in data:
            ell = [len(block)-x-1 for block, x in zip(blocks, r)]
            if data[r, i] != data[r, tuple(x-y for x, y in zip(r, i))]:
                raise AssertionError("simultaneous reversal")
            for c, count in enumerate(i):
                if count == 0:
                    row = [data[r, adjust(i, (c, k))] for k in range(r[c]+1)]
                    rows += check_row(row, ell[c])
            for c, b in combinations(range(len(r)), 2):
                l, m = ell[c], ell[b]
                if l < 1 or m < 1:
                    continue
                neg = adjust(r, (c, -1), (b, 1))
                pos = adjust(r, (c, 1), (b, -1))
                lhs = l*m*data[r, i]**2
                rhs = (l*data[neg, i]+data[neg, adjust(i, (c, -1))])
                rhs *= m*data[pos, i]+data[pos, adjust(i, (b, -1))]
                if lhs < rhs:
                    raise AssertionError(("exchange", r, i, lhs, rhs))
                exchanges += int(rhs > 0)
    print(tested, "lists,", entries, "entries,", rows, "row tests,",
          exchanges, "nontrivial exchanges")


def check_maps():
    maps = total = rows = exchanges = 0
    for diagram, three in samples():
        n, m, primal, dual, pos, roots = diagram
        forward = [uv for uv, flag in zip(primal, pos) if flag and uv[0] != uv[1]]
        backward = [uv for uv, flag in zip(dual, pos) if not flag and uv[0] != uv[1]]
        p, q = forest_rank(n, forward), forest_rank(m, backward)
        a, b = len(forward)-p, len(backward)-q
        data = pairs(diagram)
        total += sum(data.values())
        if not any(i+j == p-1 for i, j, k, l in data):
            continue
        maps += 1
        for flip_a, flip_b in product((False, True), repeat=2):
            def coeff(layer, i, j):
                point = (i, p-layer-i, j, q-layer-j)
                if flip_a:
                    point = point[1::-1]+point[2:]
                if flip_b:
                    point = point[:2]+point[3:1:-1]
                return data[point]

            for i in range(p):
                rows += check_row([coeff(1, i, j) for j in range(q)], b)
            for j in range(q):
                rows += check_row([coeff(1, i, j) for i in range(p)], a)
            for x, y, length, ell, transpose in (
                    (q, p, q, a, False), (p, q, p, b, True)):
                weights = [1+k*k for k in range(length)]
                row = [sum(weights[j]*coeff(1, j if transpose else i,
                                           i if transpose else j)
                           for j in range(x)) for i in range(y)]
                rows += check_row(row, ell)
            if not three:
                continue
            for i, j in product(range(p), range(q)):
                lhs = a*b*coeff(1, i, j)**2
                rhs = coeff(0, i, j)*(a*b*coeff(2, i, j)
                                      + b*coeff(2, i-1, j)
                                      + a*coeff(2, i, j-1)
                                      + coeff(2, i-1, j-1))
                if lhs < rhs:
                    raise AssertionError(("between pairs", i, j, lhs, rhs))
                exchanges += int(rhs > 0)
    print(total, "tree pairs,", maps, "nonempty first layers,", rows, "row tests,",
          exchanges, "three-mark exchanges")


if __name__ == "__main__":
    check_basis()
    check_maps()

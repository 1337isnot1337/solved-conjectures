"""Check the two-eigenvalue index identity by integral linear algebra.

Use python-flint and NumPy. With no arguments run all nontrivial cuts
of the nine-vertex rook graph. The optional controls use the same .edges
directory as check_overlap.py.
"""
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import sys

from flint import ctx, fmpz_mat
import numpy as np

from check_overlap import check, require

ctx.threads = 1


def rows(matrix):
    return [r for r in matrix.hnf().tolist() if any(r)]


def saturate(matrix):
    """Return the index and a row basis for the saturation."""
    if not matrix.nrows():
        return 1, matrix
    basis = rows(matrix)
    if not basis:
        return 1, fmpz_mat(0, matrix.ncols())
    b = fmpz_mat(basis)
    # For a coefficient column c, b^T c is integral iff H c is integral.
    h = fmpz_mat(rows(b.transpose()))
    index = abs(prod(int(h[i, i]) for i in range(len(basis))))
    if index == 1:
        return 1, b
    z = h.transpose().solve(b)
    require(all(v.q == 1 for v in z.entries()))
    return index, fmpz_mat([[int(v) for v in r] for r in z.tolist()])


def kernel(matrix):
    z, rank = matrix.nullspace()
    if not rank:
        return fmpz_mat(0, matrix.ncols())
    raw = z.transpose().tolist()[:rank]
    reduced = []
    for r in raw:
        divisor = gcd(*r)
        reduced.append([v // divisor for v in r])
    basis = saturate(fmpz_mat(reduced))[1]
    require(basis.nrows() == rank and not any((matrix * basis.transpose()).entries()))
    return basis


def stack(x, y):
    if not x.nrows():
        return y
    if not y.nrows():
        return x
    return fmpz_mat(x.tolist() + y.tolist())


def full(a, theta, rho):
    n = len(a)
    fields = [kernel(fmpz_mat((a - e * np.eye(n, dtype=int)).tolist()))
              for e in (theta, rho)]
    total = stack(*fields)
    require(total.nrows() == n - 1 and all(sum(row) == 0 for row in total.tolist()))
    # Dropping the last coordinate identifies the centered lattice with Z^(n-1).
    index = abs(int(fmpz_mat([r[:-1] for r in total.tolist()]).det()))
    require(index > 0)
    return fields, index


def cut(a, theta, rho, fields, index, outside):
    inside = sorted(set(range(len(a))) - set(outside))
    pos, neg = [saturate(fmpz_mat([[r[j] for j in inside] for r in u.tolist()]))
                for u in fields]
    (hp, p), (hn, n) = pos, neg
    eta, whole = saturate(stack(p, n))
    require(whole.nrows() == len(inside))
    d = p.nrows() + n.nrows() - len(inside)
    shell = a[np.ix_(outside, inside)]
    g, cross = saturate(fmpz_mat((shell[1:] - shell[:1]).tolist()))
    require(cross.nrows() == d)

    # A centered eigenvector at either spectral endpoint extends by zeros.
    w = a[np.ix_(outside, outside)]
    m = len(w)
    local = []
    for e in (theta, rho):
        b = (w - e * np.eye(m, dtype=int)).tolist()
        f = kernel(fmpz_mat(b + [[1] * m]))
        if f.nrows():
            require(not any((f * fmpz_mat(shell.tolist())).entries()))
        local.append(f)
    kappa, both = saturate(stack(*local))
    require(d == m - 1 - both.nrows())
    require(index * g == (theta - rho) ** d * hp * hn * eta * kappa)
    return d, g, hp, hn, eta, kappa


def small():
    ij = np.arange(9)
    a = ((ij[:, None] // 3 == ij // 3) ^ (ij[:, None] % 3 == ij % 3)).astype(int)
    check(a, 4)
    data = full(a, 1, -2)
    for size in range(1, 9):
        for w in combinations(range(9), size):
            cut(a, 1, -2, *data, w)
    print("Rook graph, all 510 proper nonempty subsets passed")


def controls(directory):
    files = sorted(Path(directory).glob("*.edges"))
    require(len(files) == 8)
    for f in files:
        a = np.zeros((243, 243), dtype=int)
        for line in f.read_text().splitlines():
            i, j = map(int, line.split())
            require(0 <= i < len(a) and 0 <= j < len(a) and a[i, j] == 0)
            a[i, j] = a[j, i] = 1
        check(a, 22)
        data = full(a, 4, -5)
        pairs = [(i, j) for i, j in combinations(np.flatnonzero(a[1]), 2) if a[i, j]]
        for count in (1, 2):
            anchors = [1, *[j for pair in pairs[:count] for j in pair]]
            exterior = np.flatnonzero(a[anchors].sum(axis=0) == 0)
            require(len(exterior) == (180 if count == 1 else 144))
            out = cut(a, 4, -5, *data, exterior)
            if count == 1:
                require(out[0] == 57 and out[4] == 9 ** 3)
            else:
                require(out[4] % (9 ** 5) == 0)
            print(f.name, count, out, flush=True)


if __name__ == "__main__":
    small()
    if len(sys.argv) > 1:
        controls(sys.argv[1])

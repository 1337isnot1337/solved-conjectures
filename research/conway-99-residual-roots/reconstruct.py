"""Extend an induced common exterior of two vertices.

The only inputs are the exterior adjacency and the expected full degree.
All arithmetic is integral except for an exact rational linear solve.
"""
import numpy as np
from flint import fmpz_mat


def require(condition):
    if not condition:
        raise ValueError("inconsistent common exterior")


def simple(matrix, n):
    require(matrix.shape == (n, n))
    require(((matrix == 0) | (matrix == 1)).all())
    require(not matrix.diagonal().any() and np.array_equal(matrix, matrix.T))


def check_graph(matrix, k):
    n = 1 + k*k//2
    simple(matrix, n)
    matrix = matrix.astype(np.int64)
    require((matrix.sum(axis=1) == k).all())
    require(np.array_equal(matrix @ matrix + matrix, (k-2)*np.eye(n, dtype=int) + 2))


def split(gram, indices):
    """Bipartition the connected graph of zero inner products."""
    require(len(indices) > 1)
    zero = gram[np.ix_(indices, indices)] == 0
    color = np.zeros(len(indices), dtype=int)
    color[0] = 1
    todo = [0]
    while todo:
        i = todo.pop()
        for j in np.flatnonzero(zero[i]):
            require(color[j] != color[i])
            if not color[j]:
                color[j] = -color[i]
                todo.append(j)
    require(color.all())
    return indices[color == 1], indices[color == -1]


def contacts(F, k, edge):
    n = len(F)
    K = (k-2)*np.eye(n, dtype=int) + 2 - F - F @ F
    S = np.flatnonzero(F.sum(axis=1) == k-3)
    common = np.zeros((2-edge, n), dtype=int)
    parts = (S,) if edge else split(K, S)
    for row, part in zip(common, parts):
        require(len(part) == k-4 + 2*edge)
        row[part] = 1
    K -= common.T @ common

    # Each point in S reads out a sum of two rows. Keep the intersection in both.
    seen = set()
    for u in S:
        for part in split(K, np.flatnonzero(K[u] == 1)):
            row = (K[u] == 2).astype(np.int64)
            row[part] = 1
            seen.add(tuple(row.tolist()))
    rows = np.array(sorted(seen), dtype=np.int64)
    rem = K - rows.T @ rows
    unseen = {tuple(rem[i].tolist()) for i in np.flatnonzero(rem.diagonal() == 1)}
    private = np.array(sorted(seen | unseen), dtype=np.int64)
    require(private.shape == (2*(k-2), n))
    require(((private == 0) | (private == 1)).all())
    require(np.array_equal(private.T @ private, K))
    return np.vstack([common, private])


def reconstruct(exterior, k=14):
    """Return the full graph in order (two roots, boundary, input exterior)."""
    require(k in (14, 22))
    F = np.asarray(exterior)
    n = len(F)
    edge = n - (1 + k*k//2 - 2*k)
    require(edge in (0, 1))
    c = 2-edge
    simple(F, n)
    F = F.astype(np.int64)
    require(np.isin(F.sum(axis=1), [k-4, k-3]).all())
    E = contacts(F, k, edge)
    gram = E @ E.T
    basis, dim = fmpz_mat(gram.tolist()).nullspace()
    require(dim == 1 and basis[c, 0] != 0)
    h = [basis[i, 0] for i in range(len(E))]
    require(h[:c] == [0]*c and all(abs(x) == abs(h[c]) for x in h[c:]))
    signs = np.array([int(x > 0)-int(x < 0) for x in h])
    R = np.column_stack([signs >= 0, signs <= 0]).astype(np.int64)

    # D h = (edge - 1) h, and D E = 2J - E - E F. Solve the transposed equations.
    hh = np.outer(signs, signs)
    rhs = (2 - E - E @ F) @ E.T + (edge-1)*hh
    sol = fmpz_mat((gram + hh).tolist()).solve(fmpz_mat(rhs.T.tolist()))
    require(all(x in (0, 1) for x in sol.entries()))
    D = np.array(sol.tolist(), dtype=np.int64).T
    zero = np.zeros((2, n), dtype=np.int64)
    roots = np.array([[0, edge], [edge, 0]])
    A = np.block([[roots, R.T, zero], [R, D, E], [zero.T, E.T, F]])
    check_graph(A, k)
    return A

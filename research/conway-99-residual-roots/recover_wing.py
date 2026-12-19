"""Restore two omitted wing sites from the induced graph alone."""
import numpy as np
from flint import fmpz_mat

from reconstruct import reconstruct, require, simple, split


def extend_rows(gram, Q, restrictions):
    # Solve the two systems with the same integral Gram matrix. Free
    # coefficients can be zero, since a null combination vanishes everywhere.
    mat = np.column_stack((gram[np.ix_(Q, Q)], restrictions.T))
    red, denom, rank = fmpz_mat(mat.tolist()).rref()
    pivots = []
    for i in range(rank):
        col = next(j for j in range(red.ncols()) if red[i, j])
        require(col < len(Q))
        pivots.append(Q[col])
    coeff = fmpz_mat([[red[i, j] for i in range(rank)] for j in (len(Q), len(Q)+1)])
    products = coeff * fmpz_mat(gram[pivots].tolist())
    require(all(x in (0, denom, 2*denom) for x in products.entries()))
    return np.array([[int(x//denom) for x in row] for row in products.tolist()])


def restore(exterior, k=14):
    F = np.asarray(exterior)
    n = k*k//2-2*k
    simple(F, n)
    F = F.astype(np.int64)
    deg = F.sum(axis=1)
    top = np.flatnonzero(deg == k-3)
    low = np.flatnonzero((deg == k-4) & (F[:, top].sum(axis=1) == 0))
    dangling = low[F[np.ix_(low, low)].sum(axis=1) == 1]
    require((len(top), len(low), len(dangling)) in ((k-4, 0, 0), (k-6, 3, 2)))
    U = np.setdiff1d(np.arange(n), np.r_[top, dangling])
    Q = np.flatnonzero(deg[U] == k-4)
    overlap = (k-2)*np.eye(n, dtype=int) + 2 - F - F @ F
    gram = overlap[np.ix_(U, U)]
    known = []
    for x in top:
        total = overlap[x, U]
        for side in split(gram, np.flatnonzero(total == 1)):
            row = (total == 2).astype(int)
            row[side] = 1
            known.append(row)
    known = np.array(known)
    gram -= known.T @ known
    rows = np.zeros((2, n), dtype=int)
    if len(dangling):
        sums = overlap[np.ix_(dangling, U)]
        rows[:, U] = sums-extend_rows(gram, Q, sums[:, Q])
        rows[:, dangling] = np.eye(2, dtype=int)
    else:
        missing = np.unique(gram[Q[gram[Q, Q] == 1]], axis=0)
        require(len(missing) == 4)
        rem = gram-missing.T @ missing
        idx = np.flatnonzero(rem.diagonal() == 1)
        require(len(idx) == 2*(k-4))
        rows[0, U] = rem[idx[0]]
        rows[1, U] = rem.diagonal()-rows[0, U]
    require(np.isin(rows, [0, 1]).all())
    a = int(not len(dangling))
    return np.block([[np.array([[0, a], [a, 0]]), rows], [rows.T, F]])


def complete(exterior, k=14):
    """Order in the output is roots, boundary, two missing sites, input."""
    edge_graph = restore(exterior, k)
    require((edge_graph[:2].sum(axis=1) == k-3).all())
    return reconstruct(edge_graph, k)

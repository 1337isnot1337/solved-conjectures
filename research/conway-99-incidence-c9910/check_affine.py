"""The remaining finite step for the affine eleven-grid obstruction.

Use integer arithmetic throughout. Directions are the four vectors of F2^2,
and their three bipartitions are the nonzero vectors, in the order 1, 2, 3.
Edge ij maps from chart j to chart i. Chart 10 supplies the common coordinates.
"""
from collections import Counter
from itertools import combinations, product

import numpy as np


EDGES = list(combinations(range(11), 2))
VARIABLE = list(combinations(range(10), 2))
X = np.array([[0, 0], [1, 0], [0, 1], [1, 1]], dtype=np.int16)


def nullspace(rows, p):
    """Right nullspace over p = 2 or 3, one vector per row."""
    a = np.vstack(rows) % p
    pivots, free = [], []
    for j in range(a.shape[1]):
        i = len(pivots)
        available = np.flatnonzero(a[i:, j])
        if not len(available):
            free.append(j)
            continue
        pivots.append(j)
        k = i + available[0]
        a[[k, i]] = a[[i, k]]
        a[i] = (a[i] * int(a[i, j])) % p
        other = np.flatnonzero(a[:, j])
        other = other[other != i]
        a[other] = (a[other] - a[other, j, None] * a[i]) % p
    basis = np.zeros((len(free), a.shape[1]), dtype=np.int16)
    basis[:, free] = np.eye(len(free), dtype=np.int16)
    basis[:, pivots] = -a[:len(pivots), free].T % p
    assert not np.any((np.vstack(rows) @ basis.T) % p)
    return basis


def translation_basis(sign):
    """Root-normalized antisymmetry and (S T + T (J-I)) mod 3."""
    units = np.zeros((45, 11, 11), dtype=np.int16)
    for n, (i, j) in enumerate(VARIABLE):
        units[n, i, j] = 1
        units[n, j, i] = -sign[i, j]
    ones = np.ones((11, 11), dtype=np.int16) - np.eye(11, dtype=np.int16)
    system = sign @ units + units @ ones
    coeff = nullspace(system.reshape(45, -1).T, 3)
    return (coeff @ units.reshape(45, -1)).reshape(-1, 11, 11) % 3


def translation_tables(basis, *, varying_grids=False):
    """Visit every coefficient vector in the ternary basis."""
    d = len(basis)
    if not d:
        yield np.zeros((11, 11), dtype=np.int16)
        return
    # Contract each column pair, including the square of the entry itself.
    equations = []
    pairs = VARIABLE if varying_grids else list(zip(range(11), range(11))) + EDGES
    for i, j in pairs:
        a = basis[:, :, i] @ basis[:, :, j].T
        equations.append(a + np.outer(basis[:, i, j], basis[:, i, j]))
    i, j = np.triu_indices(d)
    a = np.array(equations)
    if varying_grids:
        # A common value of the off-diagonal forms on nonroot pairs.
        a = a - a[0]
    quadratic = (a[:, i, j] + (i != j) * a[:, j, i]) % 3
    quadratic = quadratic[quadratic.any(axis=1)]
    limit = 3**d
    for first in range(0, limit, 8192):
        n = np.arange(first, min(first + 8192, limit))
        c = (n[:, None] // (3 ** np.arange(d)) % 3 - 1).astype(np.int16)
        z = c[:, i] * c[:, j]
        for a in range(0, len(quadratic), 6):
            ok = ((z @ quadratic[a:a + 6].T) % 3 == 0).all(axis=1)
            c, z = c[ok], z[ok]
            if not len(c):
                break
        for row in c:
            t = (row @ basis.reshape(d, -1)).reshape(11, 11) % 3
            residual = (t.T @ t + t * t) % 3
            if varying_grids:
                assert all(residual[i, j] == residual[0, 1] for i, j in VARIABLE)
            else:
                assert not np.any(residual)
            yield t


def lifts(sign, t):
    """Return all remaining S4 transports, as permutations of the four points."""
    # Images of basis vectors 1 and 2 determine the binary linear part.
    m = X[1 + (sign[:, :, None] * np.arange(2) + t[:, :, None]) % 3]
    m = m.swapaxes(-1, -2).astype(np.int16)
    m[np.arange(11), np.arange(11)] = np.eye(2, dtype=np.int16)
    assert np.all((m @ m.swapaxes(0, 1)) % 2 == np.eye(2))
    g = np.zeros((11, 11, 2, 90), dtype=np.int16)
    for k, (i, j) in enumerate(VARIABLE):
        g[i, j, 0, 2 * k] = g[i, j, 1, 2 * k + 1] = 1
        g[j, i] = m[j, i] @ g[i, j]
    equations = []
    for i, j in EDGES:
        by_linear = {}
        for k in range(11):
            if k in (i, j):
                continue
            key = tuple((m[i, k] @ m[k, j] % 2).ravel())
            shift = (g[i, k] + m[i, k] @ g[k, j]) % 2
            by_linear.setdefault(key, []).append(shift)
        for shifts in by_linear.values():
            # A size 1 or 2 would require the exceptional local rule.
            assert len(shifts) in (3, 6, 9)
            if len(shifts) == 3:
                equations.extend([s - shifts[0] for s in shifts[1:]])
    basis = nullspace(equations, 2)
    d = len(basis)
    coef = ((np.arange(2**d)[:, None] >> np.arange(d)) & 1).astype(np.int16)
    shift = (g.reshape(-1, 90) @ (coef @ basis).T) % 2
    shift = shift.reshape(11, 11, 2, -1).transpose(3, 0, 1, 2)
    # Encode the image (x,y) by x+2y.
    images = ((m @ X.T)[None, ...] + shift[..., None]) % 2
    return d, images[..., 0, :] + 2 * images[..., 1, :]


def check_lifts(perm):
    # Remove connections with a common invariant direction in the root gauge.
    inv = (perm == np.arange(4)).all(axis=(1, 2)).any(axis=1)
    perm = perm[~inv]
    before = len(perm)
    for i, j in EDGES:
        if not len(perm):
            break
        ks = [k for k in range(11) if k not in (i, j)]
        paths = np.take_along_axis(perm[:, i, ks], perm[:, ks, j], axis=2)
        # Every distinct two-step direction permutation occurs in triples.
        codes = np.sort(paths @ np.array([1, 4, 16, 64], dtype=np.int16), axis=1)
        keep = (codes[:, ::3] == codes[:, 2::3]).all(axis=1)
        perm = perm[keep]
    after = len(perm)
    for p in perm:
        for i, j in EDGES:
            paths = [p[i, k][p[k, j]] for k in range(11) if k not in (i, j)]
            if any(np.all(g != p[i, j]) for g in paths):
                if any(np.all(g != h) for g, h in combinations(paths, 2)):
                    break
        else:
            raise AssertionError("surviving projective connection")
    return before, after


def sign_classes():
    for blocks, complement in product(range(3), (False, True)):
        if blocks == 0 and complement:
            continue  # All negative triangles are handled in the proof.
        s = np.ones((11, 11), dtype=np.int16) - np.eye(11, dtype=np.int16)
        for block in range(blocks):
            span = slice(4 * block, 4 * block + 4)
            s[span, span] *= -1
        if complement:
            s[:10, :10] *= -1
        negative = sum(int(s[i, j] * s[j, k] * s[k, i] < 0)
                       for i, j, k in combinations(range(11), 3))
        yield negative, s


def run():
    for negative, s in sign_classes():
        basis = translation_basis(s)
        stats = Counter()
        for t in translation_tables(basis):
            if any(np.all(((s - 1) * b + t)[~np.eye(11, dtype=bool)] % 3 == 0)
                   for b in range(3)):
                stats["fixed split"] += 1
                continue
            d, perm = lifts(s, t)
            before, after = check_lifts(perm)
            stats[d, before, after] += 1
        print(negative, "dim", len(basis), "tables", stats.total(), dict(stats), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    run()

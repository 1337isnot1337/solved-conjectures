"""Reconstruct from aligned triangle exteriors, then check the full graph.

Run with Djematene's 243-vertex controls as described in overlap_sources.md.
The recovery uses integer operations only. The theorem is independent of this test.
"""
from itertools import combinations, product
from pathlib import Path
import sys

import numpy as np


def require(flag):
    if not flag:
        raise ValueError("inconsistent exterior data")


def check(a, k):
    n = 1 + k * k // 2
    require(a.shape == (n, n) and np.array_equal(a.T, a))
    require(np.all((a == 0) | (a == 1)) and not np.any(a.diagonal()))
    require(np.all(a.sum(axis=1) == k))
    require(np.array_equal(a @ a + a, (k - 2) * np.eye(n, dtype=int) + 2))


def stars(gram, size):
    """Return the incidence columns of a simple graph of minimum degree >= 4."""
    meets = gram > 0
    found = set()
    for i in range(len(gram)):
        # Common incident edges of a meeting pair comprise the star
        # and possibly the edge joining the other two ends.
        for j in np.flatnonzero(gram[i] == 1):
            group = np.flatnonzero(meets[i] & meets[j])
            m = meets[np.ix_(group, group)].sum(axis=1)
            found.add(tuple(group[m >= 4]))
        if len(found) == size:
            break
    require(len(found) == size)
    a = np.zeros((len(gram), size), dtype=int)
    for j, group in enumerate(sorted(found)):
        a[list(group), j] = 1
    require(np.array_equal(a @ a.T, gram))
    return a


def subset_sums(block, count):
    return [(t, block[:, t].sum(axis=1))
            for t in combinations(range(block.shape[1]), count)]


def recover(parts, k=14):
    """Each input is a pair of outer-point indices and its induced adjacency."""
    n = k * (k - 2) // 2
    require(k >= 14 and k % 2 == 0 and len(parts) == 3)
    b = np.zeros((n, n), dtype=int)
    groups = np.zeros(n, dtype=int)
    for j, (ids, mat) in enumerate(parts):
        require(len(set(ids)) == len(ids) == (k - 2) * (k - 4) // 2)
        require(min(ids) >= 0 and max(ids) < n)
        groups[list(ids)] += 1 << j
        b[np.ix_(ids, ids)] = mat
    require(all(np.array_equal(b[np.ix_(idx, idx)], mat) for idx, mat in parts))
    w = np.flatnonzero(groups == 7)
    # c[i] uses the two selected axes OTHER than i.
    x = [np.flatnonzero(groups == 7 - (1 << i)) for i in range(3)]
    c = [np.flatnonzero(groups == (1 << i)) for i in range(3)]
    require(len(w) == (k - 6) * (k - 8) // 2)
    require(all(len(v) == 2 * (k - 6) for v in x))
    require(all(len(v) == 4 for v in c))

    def labels(rows, size):
        adj = b[rows]
        return stars((k - 2) * np.eye(len(rows), dtype=int) + 2
                     - adj[:, rows] - adj @ adj.T, size)

    ordinary = labels(w, k - 6)
    for i in range(3):
        for u in x[i]:
            # Only the four opposite corners can still be missing here.
            target = 2 - b[w, u] - b[w] @ b[u]
            count = k - 2 - int(b[u].sum())
            cand = [t for t, total in subset_sums(b[np.ix_(w, c[i])], count)
                    if np.any(np.all(ordinary.T + total == target, axis=1))]
            require(len(cand) == 1)
            ids = c[i][list(cand[0])]
            b[u, ids] = b[ids, u] = 1

    u = np.concatenate([w, *x])
    a = np.zeros((n, k), dtype=int)
    a[u] = labels(u, k)
    pair = [np.flatnonzero((a[w].sum(axis=0) == 0) & (a[v].sum(axis=0) > 0))
            for v in x]
    require(all(len(t) == 2 for t in pair))
    # Test the two labels and the contacts with both other four-sets together.
    for i, j, h in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        for v in c[i]:
            target = 2 - b[u, v] - b[u] @ b[v]
            count = k - 2 - int(b[v].sum())
            solutions = []
            for m in range(max(0, count - 2), min(2, count) + 1):
                left = subset_sums(b[np.ix_(u, c[j])], m)
                right = subset_sums(b[np.ix_(u, c[h])], count - m)
                for (p, vp), (q, vq) in product(left, right):
                    residual = target - vp - vq
                    for l, r in product(pair[j], pair[h]):
                        if np.array_equal(a[u, l] + a[u, r], residual):
                            solutions.append((l, r, p, q))
            require(len(solutions) == 1)
            l, r, p, q = solutions[0]
            a[v, [l, r]] = 1
            b[v, c[j][list(p)]] = b[v, c[h][list(q)]] = 1

    return finish(b, a, k)


def recover_large_pair(parts, k):
    """Two aligned exteriors for degree >= 20, where support tests suffice.

    The corners were removed from the input. Their indices come last
    in the recovered outer graph, in order of their incidence signatures.
    """
    require(k >= 20 and len(parts) == 2)
    n = k * (k - 2) // 2
    b = np.zeros((n, n), dtype=int)
    ids = []
    for group, mat in parts:
        ids.append(set(group))
        b[np.ix_(group, group)] = mat
    require(ids[0] | ids[1] == set(range(n - 4)))
    require(all(np.array_equal(b[np.ix_(g, g)], mat) for g, mat in parts))
    w = sorted(ids[0] & ids[1])
    x, y = sorted(ids[0] - ids[1]), sorted(ids[1] - ids[0])
    c = list(range(n - 4, n))
    z = b[np.ix_(w, w)]
    gram = (k - 2) * np.eye(len(w), dtype=int) + 2 - z - b[w] @ b[w].T
    # Each ordinary star keeps at least k - 14 rows with no corner mark.
    clean = np.flatnonzero(gram.diagonal() == 2)
    sub = stars(gram[np.ix_(clean, clean)], k - 4)
    ordinary = ((gram[:, clean] > 0) @ sub == sub.sum(axis=0)).astype(int)
    marks = gram - ordinary @ ordinary.T
    singles = np.flatnonzero(marks.diagonal() == 1)
    corners = np.unique(marks[:, singles], axis=1)
    require(corners.shape[1] == 4 and np.array_equal(corners @ corners.T, marks))
    b[np.ix_(w, c)] = corners
    b[np.ix_(c, w)] = corners.T
    # At corners, at most four columns must be added. At single-axis
    # vertices there are at most five, counting one ordinary anchor.
    # A spurious column of weight >= 12 cannot be covered by these.
    for block, choices in [(c, x + y + c), (x, y), (y, x)]:
        columns = b[np.ix_(w, choices)]
        if block != c:
            columns = np.column_stack((columns, ordinary))
        for u in block:
            residual = 2 - b[w, u] - b[w] @ b[u]
            present = np.all(columns <= residual[:, None], axis=0)
            require(np.array_equal(columns @ present, residual))
            b[u, choices] = present[:len(choices)]
        if block == c:
            b[np.ix_(x + y, c)] = b[np.ix_(c, x + y)].T
    a = stars((k - 2) * np.eye(n, dtype=int) + 2 - b - b @ b.T, k)
    return finish(b, a, k)


def finish(b, a, k):
    n = len(b)
    near = np.ones((k, k), dtype=int) + (k - 3) * np.eye(k, dtype=int) - a.T @ a
    g = np.zeros((n + k + 1, n + k + 1), dtype=int)
    g[:n, :n], g[n:-1, n:-1] = b, near
    g[:n, n:-1], g[n:-1, :n] = a, a.T
    g[-1, n:-1] = g[n:-1, -1] = 1
    check(g, k)
    return g


def test(a, root, triangles, rng):
    outer = np.flatnonzero((a[root] == 0) & (np.arange(len(a)) != root))
    near = np.flatnonzero(a[root])
    rng.shuffle(outer)
    parts = []
    for t in triangles:
        ids = np.flatnonzero(a[np.ix_(t, outer)].sum(axis=0) == 0)
        rng.shuffle(ids)
        parts.append((ids, a[np.ix_(outer[ids], outer[ids])]))
    actual = recover(parts, len(near))
    compare(a, root, near, outer, actual)

    # Supply only the first two exteriors with fresh visible indices.
    visible = np.array(sorted(set(parts[0][0]) | set(parts[1][0])))
    common = np.array(sorted(set(parts[0][0]) & set(parts[1][0])))
    hidden = set(range(len(outer))) - set(visible)

    def signature(v):
        return tuple(a[outer[common], outer[v]])

    pair = [(np.searchsorted(visible, ids), mat) for ids, mat in parts[:2]]
    recovered = recover_large_pair(pair, len(near))
    order = [*visible, *sorted(hidden, key=signature)]
    compare(a, root, near, outer[order], recovered)


def compare(a, root, near, outer, actual):
    # Identify the recovered neighbor order only after reconstruction.
    patterns = {a[outer, z].tobytes(): z for z in near}
    permutation = [patterns[actual[:len(outer), j].tobytes()]
                   for j in range(len(outer), len(a) - 1)]
    ids = [*outer, *permutation, root]
    require(np.array_equal(actual, a[np.ix_(ids, ids)]))


def main(directory):
    rng = np.random.default_rng(9915)
    files = sorted(Path(directory).glob("*.edges"))
    require(len(files) == 8)
    for f in files:
        a = np.zeros((243, 243), dtype=int)
        for line in f.read_text().splitlines():
            i, j = map(int, line.split())
            require(0 <= i < len(a) and 0 <= j < len(a) and a[i, j] == 0)
            a[i, j] = a[j, i] = 1
        check(a, 22)
        for root in [0, 1, 2, 17, 55, 128, 200, 242]:
            pairs = [(i, j) for i, j in combinations(np.flatnonzero(a[root]), 2)
                     if a[i, j]]
            for _ in range(2):
                rng.shuffle(pairs)
                test(a, root, pairs[:3], rng)
        print(f.name, "16 aligned pairs and 16 aligned triples recovered")


if __name__ == "__main__":
    main(sys.argv[1])

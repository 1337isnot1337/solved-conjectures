"""Recover a Conway graph from the labelled triangle exterior in SPLIT.md."""

from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

from flint import fmpz_mat
import numpy as np


def require(condition, message):
    if not condition:
        raise ValueError(message)


def binary(a):
    return ((a == 0) | (a == 1)).all()


def identity(m):
    return np.eye(m, dtype=np.int64)


def pairs(m):
    return [(i, j) for i, j in combinations(range(m), 2) if (i ^ 1) != j]


def row_signs(s, gram):
    support = (s == 1).astype(np.int64)
    overlap = support.T @ support
    u = np.zeros_like(s)
    for i, row in enumerate(support):
        sites = np.flatnonzero(row)
        require(len(sites) > 0, "empty support")
        seed = sites[0]
        u[i, seed] = 1
        stack = [seed]
        while stack:
            j = stack.pop()
            adjacent = sites[overlap[j, sites] == 1]
            new = adjacent[u[i, adjacent] == 0]
            u[i, new] = u[i, j]*gram[j, new]
            require((np.abs(u[i, adjacent]) == 1).all(), "invalid sign")
            require((u[i, j]*u[i, adjacent] == gram[j, adjacent]).all(), "sign cycle")
            stack.extend(new)
        require((u[i, sites] != 0).all(), "disconnected support")
    require((u.T @ u == gram).all(), "wrong Gram matrix")
    kernel, nullity = fmpz_mat((u @ u.T).tolist()).nullspace()
    require(nullity == 1, "wrong signed rank")
    v = [int(kernel[i, 0]) for i in range(len(u))]
    require(v[0] != 0 and all(abs(x) == abs(v[0]) for x in v), "unaligned signs")
    return u * np.array([x // v[0] for x in v], dtype=np.int64)[:, None]


def recover(exterior, m=12):
    """Return adjacency in order r,p,q,C,X,Y,W or reject the proposed exterior."""
    require(m >= 12 and m % 2 == 0, "invalid wing size")
    labels = pairs(m)
    n = len(labels)
    e = np.asarray(exterior)
    require(e.shape == (n, n) and binary(e), "invalid exterior")
    e = e.astype(np.int64)
    require((e == e.T).all() and not e.diagonal().any(), "not simple")
    require((e.sum(axis=0) == m-4).all(), "wrong exterior degrees")
    z = identity(m)[labels].sum(axis=1).T
    mate = identity(m)[np.arange(m) ^ 1]
    s = 2 - (identity(m)+mate) @ z - z @ e
    require(((0 <= s) & (s <= 2)).all(), "bad contact sums")
    gram = 2*(m*identity(n)+2-e @ e-e-z.T @ z)-s.T @ s
    u = row_signs(s, gram)
    p, q = (s+u)//2, (s-u)//2
    a = (m-3)*identity(m)+1-p @ p.T
    b = (m-3)*identity(m)+1-q @ q.T
    h = 2-identity(m)-p @ q.T
    cross = h + a @ h + h @ b - 2*a @ h @ b
    require(not (cross % 3).any(), "nonintegral cross matching")
    cross //= 3
    c = identity(m)
    stars = np.repeat(identity(3), m, axis=1)
    shell = np.block([[mate, c, c], [c, a, cross], [c, cross.T, b]])
    incidence = np.vstack((z, p, q))
    zero = np.zeros((3, n), dtype=np.int64)
    t = np.block([[1-identity(3), stars, zero],
                  [stars.T, shell, incidence],
                  [zero.T, incidence.T, e]])
    k = m+2
    require(len(t) == 1+k*k//2 and binary(t), "bad order or entries")
    require((t == t.T).all() and not t.diagonal().any(), "bad symmetry or loops")
    require((t.sum(axis=1) == k).all(), "bad degrees")
    require((t @ t + t == m*identity(len(t)) + 2).all(), "bad common neighbors")
    return t


def test_graph(g, all_roots):
    # Mark a triangle and a root, and compare the complete reconstructed matrix.
    count = 0
    for r in sorted(g):
        for p in sorted(g[r]):
            q, = g[r] & g[p]
            if q < p:
                continue
            c = []
            for i in sorted(g[r] - {p, q}):
                j, = g[i] & g[r]
                if i < j:
                    c.extend((i, j))
            m = len(c)

            def outside(i, j):
                w, = (g[i] & g[j]) - {r}
                return w

            x = [outside(p, i) for i in c]
            y = [outside(q, i) for i in c]
            w = [outside(c[i], c[j]) for i, j in pairs(m)]
            order = [r, p, q] + c + x + y + w
            assert len(set(order)) == len(order) == len(g)
            orig = np.array([[int(j in g[i]) for j in order] for i in order])
            ans = recover(orig[-len(w):, -len(w):], m)
            swap = np.arange(len(order))
            swap[1:3] = [2, 1]
            swap[3+m:3+3*m] = np.r_[3+2*m:3+3*m, 3+m:3+2*m]
            assert np.array_equal(orig, ans) or np.array_equal(orig, ans[np.ix_(swap, swap)])
            count += 1
            if not all_roots:
                return count
    return count


if __name__ == "__main__":
    require(__debug__, "enable assertions")
    if len(sys.argv) == 1:
        source = Path(__file__).resolve().parent.parent / "conway-99-rooted" / "check.py"
        _, graph = run_path(str(source))["ternary_graph"]()
        print("ternary control:", test_graph(graph, False))
    for filename in sys.argv[1:]:
        graph = {i: set() for i in range(243)}
        for line in Path(filename).read_text().splitlines():
            a, b = map(int, line.split())
            graph[a].add(b)
            graph[b].add(a)
        print(Path(filename).name, test_graph(graph, True), flush=True)

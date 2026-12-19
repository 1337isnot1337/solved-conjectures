#!/usr/bin/env python3
"""Recover the nine- and 243-site controls from the missing projection."""
from pathlib import Path
import sys

from flint import fmpq, fmpq_mat

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import ternary_graph


def control(adj, r):
    points = list(adj)
    v = points[0]
    n, k = len(points), len(adj[v])
    known = {v} | set(adj[v])
    outside = [x for x in points if x not in known]
    # One extra dependence occurs among the four neighbours in the rook example.
    anchors = sorted(adj[v])
    c, q = fmpq(k - r, n), 2*r + 1

    def negative(left, right):
        return fmpq_mat([[r*(i == j) + c - int(j in adj[i]) for j in right]
                        for i in left])

    if n == 9:
        anchors = anchors[:3]
    m = negative(anchors, anchors)
    h = negative(anchors, outside)
    y = negative(outside, outside)
    b = fmpq_mat([[int(j in adj[i]) for j in outside] for i in adj[v]])
    assert m.det() != 0
    fixed = h.transpose() * m.inv() * h
    missing = (y - fixed) / q
    assert missing == missing.transpose() and missing * missing == missing
    assert b * missing == fmpq_mat(k, len(outside))
    rank = int(sum(missing[i, i] for i in range(len(outside))))
    recovered = fmpq_mat([[r*(i == j) + c for j in outside] for i in outside])
    recovered -= fixed + q * missing
    assert all(recovered[i, j] == int(y in adj[x])
               for i, x in enumerate(outside) for j, y in enumerate(outside))
    print('sites, residual rank', n, rank)
    return rank


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    cells = [(i, j) for i in range(3) for j in range(3)]
    rook = {x: {y for y in cells if (x[0] == y[0]) != (x[1] == y[1])}
            for x in cells}
    assert control(rook, 1) == 1
    assert control(ternary_graph()[1], 4) == 88

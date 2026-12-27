#!/usr/bin/env python3
"""Exact finite checks for the almost-complete-cut argument.

Enumerate bipartite graphs with three vertices per side and a distinguished
ordered edge c,x. Check the linear obstruction to recoloring and its use
with two light colors. This is a small-case check, not a proof of the bound.
"""

from fractions import Fraction
from itertools import product


def reduced(rows):
    """A dictionary of rational basis rows in echelon form."""
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i in range(len(v)):
            a = v[i]
            if not a:
                continue
            if i not in basis:
                basis[i] = tuple(c / a for c in v)
                break
            v = [c - a * b for c, b in zip(v, basis[i])]
    return basis


def assert_implied(rows, target):
    rank = len(reduced(rows))
    assert len(reduced([*rows, target])) == rank, (rows, target)


def check():
    # The second pivot appears only after the first elimination.
    assert len(reduced([[1, 1], [1, 0]])) == 2
    assert len(reduced([[1, 1], [1, 1]])) == 1
    # The first three vertices are in P. Their intended color is 2.
    # The last three are in Q. Their intended color is 3.
    n = 6
    vertices = range(n)
    intended = (2, 2, 2, 3, 3, 3)
    c, x = 0, 3
    edge_set = [(i, j) for i in range(3) for j in range(3, 6) if (i, j) != (c, x)]
    unit = [tuple(int(u == v) for v in vertices) for u in vertices]
    cases = conflicts = propagated = 0
    for keep in product((False, True), repeat=len(edge_set)):
        edges = [(c, x)] + [e for e, ok in zip(edge_set, keep) if ok]
        adj = [set() for _ in vertices]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        rows = [
            tuple((1 + len(adj[v])) * int(u == v) - int(u in adj[v]) for u in vertices)
            for v in vertices
            if v not in adj[c]
        ]
        boundary = [unit[u] for u in adj[c]]
        assert len(reduced(rows + boundary)) == n

        for a, b, d, e in product(range(4), repeat=4):
            color = (2, a, b, 0, d, e)
            if any(color[u] == color[v] for u, v in edges):
                continue
            cases += 1
            light = [v for v in vertices if v != x and color[v] < 2]
            # A single witness may have any number of columns of each
            # color. Collapse them to the sums h0 and h1. The row equations
            # are h0+h1=0. The support equations kill the matching color
            # component at each other light vertex.
            system = rows + [unit[v] for v in light]
            new = list(color)
            new[x] = intended[x]
            reached = {x}
            while True:
                todo = {v for u in reached for v in adj[u]
                        if v not in reached and new[v] == new[u]}
                if not todo:
                    break
                reached.update(todo)
                for v in todo:
                    new[v] = intended[v]
            assert all(new[u] != new[v] for u, v in edges)
            for terminal in (2, 3):
                eligible = [v for v in vertices
                            if intended[v] == terminal and color[v] != terminal]
                for hit in product((0, 1), repeat=len(eligible)):
                    neighbors = {v for v, yes in zip(eligible, hit) if yes}
                    if not neighbors & reached:
                        continue
                    conflicts += 1
                    propagated += int(x not in neighbors)
                    test = tuple(int(v in neighbors) for v in vertices)
                    assert_implied(system + [test], unit[x])
    assert propagated > 0
    print(f"256 bipartite graphs, {cases} proper assignments, "
          f"{conflicts} terminal obstructions, {propagated} indirect.")


def check_column_sums():
    # Independent check of the reduction from several matrix columns to
    # one harmonic vector. The marked column is 0. Every row sums to zero.
    for width in range(1, 7):
        I = range(width)
        unit = [tuple(int(i == j) for j in I) for i in I]
        for tail in product((0, 1), repeat=width-1):
            colors = (0, *tail)
            row_sum = tuple(1 for _ in I)
            d0 = tuple(int(k == 0) for k in colors)
            for light in (0, 1):
                zeros = [unit[j] for j in I if colors[j] == light]
                assert_implied([row_sum, *zeros], d0)
            zeros = [unit[j] for j in I if j and colors[j] == 0]
            assert_implied([row_sum, *zeros], tuple(a-b for a, b in zip(d0, unit[0])))
    print("63 two-color column splits through width 6.")


if __name__ == "__main__":
    check()
    check_column_sums()

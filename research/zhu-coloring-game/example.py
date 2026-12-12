#!/usr/bin/env python3
"""Print the 6-versus-7 example from reversal.md in DIMACS edge format.

Vertices are numbered from 1. The assertions check the size, simplicity
and an ordinary six-coloring. The game strategies are in the proof.
"""
from itertools import combinations, product


def example():
    colors = {}
    edges = []

    def take(n, color):
        vertices = range(len(colors) + 1, len(colors) + n + 1)
        colors.update(dict.fromkeys(vertices, color))
        return list(vertices)

    def join(left, right):
        edges.extend(product(left, right))

    z = take(1, 0)
    for _ in range(2):
        clique = [take(1, color)[0] for color in range(1, 6)]
        edges.extend(combinations(z + clique, 2))

    for _ in range(3):
        u, a, group_b, b = take(3, 0), take(3, 0), take(3, 2), take(1, 2)
        w = group_b + b
        join(a, b)
        for _ in range(12):
            # Binary heap indices 1 through 7 are internal, 8 through 15 leaves.
            internal = take(7, 2)
            w.extend(internal)
            for leaf in range(8, 16):
                x, y, satellites = take(3, 0), take(7, 1), take(4, 2)
                w.extend(satellites)
                join(x, y)
                join(satellites[:1], x)
                for j, t in enumerate(satellites[1:]):
                    join([t], y[2*j:2*j+2])
                join(a, satellites)
                ancestors = [internal[(leaf >> h) - 1] for h in (1, 2, 3)]
                join(group_b + b + ancestors, x + y)
        join(z + u, w)

    assert len(colors) == 4325 and len(edges) == 37959
    assert all(colors[i] != colors[j] for i, j in edges)
    assert len({tuple(sorted(e)) for e in edges}) == len(edges)
    return len(colors), edges


if __name__ == "__main__":
    n, edges = example()
    print("p edge", n, len(edges))
    for i, j in edges:
        print("e", i, j)

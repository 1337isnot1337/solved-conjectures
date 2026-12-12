#!/usr/bin/env python3
"""Exact checks of small trees and pendant-star grids in SQUARES.md."""
from itertools import product
from math import isqrt


def obstruction(point_count, partitions):
    """Can one block from each partition cover all points?"""
    def covers(rest, available):
        if not rest:
            return True
        if sum(max((v & rest).bit_count() for v in blocks)
               for blocks in available) < rest.bit_count():
            return False
        pivot = rest & -rest
        for i, blocks in enumerate(available):
            block = next(v for v in blocks if v & pivot)
            if covers(rest & ~block, available[:i] + available[i + 1:]):
                return True
        return False

    return covers((1 << point_count) - 1, partitions)


def grid(a, leaf):
    t = a - int(leaf)
    signs = (-1, 1)
    points = list(product(signs, signs, range(2 - t, t, 2), signs if leaf else (0,)))
    partitions = []
    for b in range(1, a + 1):
        if not leaf and b == a - 1 and a <= 5:
            continue
        root = isqrt(b)
        for mu in ((root, -root) if root**2 == b else (None,)):
            levels = {}
            for i, (x, z, y, w) in enumerate(points):
                # The form is mu*u + v. For irrational mu compare both integers.
                if leaf:
                    u, v = x + (b - a) * z, y + (b - a + 1) * w
                else:
                    u, v = x, y + (b - a) * z
                value = (u, v) if mu is None else mu * u + v
                levels[value] = levels.get(value, 0) | (1 << i)
            partitions.append(tuple(levels.values()))
    return len(points), partitions



def rooted(tree, vertex, parent=-1):
    return tuple(sorted(rooted(tree, w, vertex) for w in tree[vertex] if w != parent))


def extend(trees):
    result = {}
    for tree in trees:
        n = len(tree)
        for v in range(n):
            new = tree + [(v,)]
            new[v] += (n,)
            result[min(rooted(new, u) for u in range(n + 1))] = new
    return list(result.values())


def echelon(rows):
    """Integer row elimination over Q, returning one row per pivot."""
    basis = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in basis:
                basis[i] = row
                break
            p = basis[i]
            row = [p[i] * x - row[i] * y for x, y in zip(row, p)]
    return basis


def small_tree(tree):
    n = len(tree)
    adj = [[int(v in neighbors) for v in range(n)] for neighbors in tree]
    square = [[sum(adj[u][w] for w in neighbors) for u in range(n)]
              for neighbors in tree]
    bases = []
    for b in range(n):
        root = isqrt(b)
        for mu in (sorted({root, -root}) if root**2 == b else (None,)):
            matrix, shift = (square, b) if mu is None else (adj, mu)
            basis = echelon([[x - shift * (i == j) for j, x in enumerate(row)]
                             for i, row in enumerate(matrix)])
            if len(basis) < n:
                bases.append(list(basis.values()))
    for signs in product((-1, 1), repeat=n - 1):
        if all(len(echelon(rows + [(1,) + signs])) > len(rows) for rows in bases):
            return
    raise ArithmeticError(("no signing", tree))


if __name__ == "__main__":
    trees = [[()]]
    total = 0
    for n in range(2, 13):
        trees = extend(trees)
        if n >= 3:
            for tree in trees:
                small_tree(tree)
            total += len(trees)
    if total != 985:
        raise ArithmeticError(("tree count", total))
    print(f"All {total} trees of orders 3 through 12 passed.")
    count = 0
    for a in range(3, 17):
        for leaf in (False, True):
            n, parts = grid(a, leaf)
            if n != (8 * (a - 2) if leaf else 4 * (a - 1)):
                raise ArithmeticError(("grid size", a, leaf))
            if len(parts) != a + isqrt(a) - (not leaf and a <= 5) * (1 + (a == 5)):
                raise ArithmeticError(("factor count", a, leaf))
            if obstruction(n, parts):
                raise ArithmeticError(("cover", a, leaf))
            count += 1
    print(f"All {count} star grids resist a cover.")

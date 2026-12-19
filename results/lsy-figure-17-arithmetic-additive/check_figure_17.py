#!/usr/bin/env python3
"""Finite checks for the Figure 17 game of Larsson, Saha and Yokoo.

The game has two heaps (X, Y). A move subtracts (a, 2a), (3a, 4a) or (4a, 6a)
from both heaps at once, if neither becomes negative. The player with no move
loses. This script computes the game by brute force on a finite box and checks

1. for a = 1, 2, 3, that the Sprague-Grundy value equals the closed formula
   in normalized coordinates x = X // a, z = Y // (2a);
2. for a = 1, that the losing positions are exactly the cells reached from the
   seeds of Figure 17 by its colouring update rules, segment by segment.

The Lean module lean/Conjectures/LSYFigure17.lean proves both statements on the
whole board; this script is an independent finite cross-check of the statement.

Usage: python3 check_figure_17.py [WIDTH]
"""

import sys


def grundy_table(a, width, height):
    moves = [(a, 2 * a), (3 * a, 4 * a), (4 * a, 6 * a)]
    g = [[0] * height for _ in range(width)]
    for x in range(width):
        for y in range(height):
            seen = {g[x - dx][y - dy] for dx, dy in moves if dx <= x and dy <= y}
            v = 0
            while v in seen:
                v += 1
            g[x][y] = v
    return g


def formula(x, z):
    """Grundy value from the contributor's table, in normalized coordinates."""
    u, v = 3 * z - 2 * x, 6 * x - 7 * z
    if u <= 0:
        return z % 4
    if v <= 0:
        return [0, 1, 0, 1, 2, 3, 2][x % 7]
    return [0, 3, 2, 3, 2, 1, 0, 1][v % 8]


def figure_17_colouring(width, height):
    """Cells reached by the update rules in the caption of Figure 17 (a = 1)."""
    rules = {
        "purple": [("green", (2, 4)), ("blue", (6, 8))],
        "green": [("purple", (5, 8)), ("blue", (6, 8))],
        "blue": [("blue", (6, 8))],
        "red": [("yellow", (2, 4))],
        "yellow": [("red", (5, 8))],
    }
    seeds = [("purple", (0, 0)), ("purple", (0, 1))]           # origin, both parity copies
    seeds += [("blue", (x, y)) for x in range(1, width) for y in (0, 1)]  # lower segment
    seeds += [("red", (0, y)) for y in range(2, height)]       # upper segment
    reached, stack = set(), list(seeds)
    while stack:
        colour, (x, y) = stack.pop()
        if x >= width or y >= height or (colour, (x, y)) in reached:
            continue
        reached.add((colour, (x, y)))
        for new, (dx, dy) in rules[colour]:
            stack.append((new, (x + dx, y + dy)))
    return {cell for _, cell in reached}


def main():
    width = int(sys.argv[1]) if len(sys.argv) > 1 else 240
    height = 2 * width
    for a in (1, 2, 3):
        g = grundy_table(a, width, height)
        bad = [(x, y) for x in range(width) for y in range(height) if g[x][y] != formula(x // a, y // (2 * a))]
        assert not bad, (a, bad[:5])
        print(f"a = {a}: Grundy formula matches brute force on {width} x {height}")
        if a == 1:
            losing = {(x, y) for x in range(width) for y in range(height) if g[x][y] == 0}
            coloured = figure_17_colouring(width, height)
            assert losing == coloured, (sorted(losing - coloured)[:5], sorted(coloured - losing)[:5])
            print(f"a = 1: the Figure 17 colouring gives exactly the {len(losing)} losing positions")


if __name__ == "__main__":
    main()

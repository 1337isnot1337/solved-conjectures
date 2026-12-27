"""Direct row enumeration for a parameter-six closed partial Latin array."""
from itertools import product

ROWS = (
    "AF....DB",
    "CB.E...A",
    ".AC..D..",
    "E..D..FC",
    "F...E.C.",
    "...CAF..",
    "..B...AD",
)


def check(square):
    h = len(square)-1
    assert tuple(map(len, square)) == (h+2,)*(h+1)
    alphabet = set("ABCDEF")
    for line in (*square, *zip(*square)):
        filled = [s for s in line if s != "."]
        assert len(set(filled)) == len(filled) and set(filled) <= alphabet
    used = set()
    omitted = set()
    count = []
    for i, row in enumerate(square):
        ways = 0
        choices = [[j for j, s in enumerate(line) if s != "."]
                   for k, line in enumerate(square) if k != i]
        for cols in product(*choices):
            if len(set(cols)) != h:
                continue
            cells = list(zip((k for k in range(h+1) if k != i), cols))
            if {square[r][c] for r, c in cells} != alphabet:
                continue
            ways += 1
            used.update(cells)
            for j in set(range(h+2)) - set(cols):
                assert row[j] != ".", (i, j, cells)
                omitted.add((i, j))
        count.append(ways)
    assert all(count) and len({c for r, c in omitted}) == h+2
    print("matching count", sum(count), "by missing row", count)
    print("cells used in a matching", len(used), "cells required", len(omitted))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    check(ROWS)

#!/usr/bin/env python3
"""Local four-tag necessary-condition check for the final 3+1+1+1 branch."""
from itertools import combinations, permutations

MODULES = (
    ("abtww", {"ab": (2, 4), "at": (2, 6), "bt": (2, 6),
               "aw": (4, 8), "bw": (4, 8), "tw": (2,)}),
    ("btwqq", {"bt": (2, 6), "bw": (4, 6), "bq": (4, 6),
               "tw": (2, 4), "tq": (4, 8), "wq": (2, 6)}),
    ("bwquu", {"bw": (4, 6), "bq": (4, 6), "bu": (4, 6, 8),
               "qw": (2, 4, 6), "uw": (4, 6, 8), "qu": (2, 6)}),
)
OPPOSITE = (
    ("bdmxx", {"bd": (2, 4), "bm": (2, 4), "dm": (2, 4), "bx": (2, 6),
               "dx": (2, 6), "mx": (4,)}),
    ("bdxyy", {"bd": (2, 4), "bx": (2, 6), "dx": (2, 6),
               "by": (4, 6), "dy": (4, 6), "xy": (2, 6)}),
)


def returns(table, a, b):
    return (0,) if a == b else (table.get(a + b) or table[b + a])


def main():
    cards = 0
    for left, left_paths in MODULES:
        for right, right_paths in OPPOSITE:
            for left_indices in combinations(range(5), 4):
                for right_indices in permutations(range(5), 4):
                    cards += 1
                    tags = tuple((left[i], right[j])
                                 for i, j in zip(left_indices, right_indices))
                    duplicate = len(set(tags)) != 4
                    obstruction = any(
                        2 + x + y in (4, 8)
                        for (a, b), (c, d) in combinations(tags, 2)
                        for x in returns(left_paths, a, c)
                        for y in returns(right_paths, b, d)
                    )
                    assert duplicate or obstruction, (left, right, tags)
    assert cards == 3600
    print("All 3,600 four-tag assignments contain a literal repeat or a physical 4-/8-cycle pair.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check the local quadruple-seam table in the both-overlap proof."""
from itertools import combinations, permutations

Y = [
    ("aatww", {"at": (4,), "aw": (6,), "tw": (2,)}),
    ("awwxx", {"aw": (4, 6), "ax": (2, 6), "wx": (4, 8)}),
    ("awxqq", {"aw": (4, 6), "ax": (2, 6), "wx": (2, 4, 8),
               "aq": (4, 6, 8), "wq": (2, 6), "xq": (2, 6)}),
]
Z = [
    ("bbmdd", {"bd": (4,), "bm": (2,), "dm": (2,)}),
    ("bdmxx", {"bd": (2, 4), "bm": (2, 4), "dm": (2, 4),
               "bx": (2, 6), "dx": (2, 6), "mx": (4,)}),
    ("bdxyy", {"bd": (2, 4), "bx": (2, 6), "dx": (2, 6),
               "by": (4, 6), "dy": (4, 6), "xy": (2, 6)}),
]
EXPECTED = {
    (1, 1): {("ab", "ad", "tb", "wm"), ("ab", "ad", "td", "wm")},
    (1, 2): {("am", "ax", "tx", "wb"), ("am", "ax", "tx", "wd")},
    (2, 1): {("wb", "wd", "xb", "xd")},
}


def paths(table, u, v):
    return (0,) if u == v else (table.get(u + v) or table[v + u])


def candidates(ports_l, tbl_l, ports_r, tbl_r, size):
    valid = set()
    for left in combinations(range(5), size):
        for right in permutations(range(5), size):
            tags = tuple((ports_l[i], ports_r[j]) for i, j in zip(left, right))
            if len(set(tags)) != size:
                continue
            if all(
                2 + x + y not in (4, 8)
                for (u, v), (s, t) in combinations(tags, 2)
                for x in paths(tbl_l, u, s)
                for y in paths(tbl_r, v, t)
            ):
                valid.add(tuple(sorted(u + v for u, v in tags)))
    return valid


def main():
    for i, (l, tbl_l) in enumerate(Y, 1):
        for j, (r, tbl_r) in enumerate(Z, 1):
            assert candidates(l, tbl_l, r, tbl_r, 4) == EXPECTED.get((i, j), set()), (i, j)
            assert not candidates(l, tbl_l, r, tbl_r, 5), (i, j)
    print("Checked all nine port-type pairs: five listed quadruples and no quintuple.")


if __name__ == "__main__":
    main()

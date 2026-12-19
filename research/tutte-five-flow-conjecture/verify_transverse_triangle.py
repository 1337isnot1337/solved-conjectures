#!/usr/bin/env python3
"""Check the six-terminal identity at one bank of an activated triangle."""

from itertools import permutations, product

from verify_bipartite_six_cut import rank
from verify_connected_seven_port import indicator, partitions


def main():
    parts = partitions(6)

    def row(word):
        return tuple(indicator(word, part) for part in parts)

    diagonal = row((1, 4, 1, 4, 1, 4))
    other_capped = [row((1, 4, p, -p, r, -r)) for p, r in product(range(1, 5), repeat=2)
                    if (p, r) != (1, 1)]
    grid = tuple(product((2, 3, 4), (1, 2, 3)))
    active = {(a, p, r): row((a, -a, p, 1-p, r, -1-r))
              for a in range(1, 5) for p, r in grid}
    checks = 0
    for free, confined in permutations(range(1, 5), 2):
        for axis, levels in enumerate(((2, 3, 4), (1, 2, 3))):
            for level in levels:
                zeros = other_capped + [
                    values for (a, p, r), values in active.items()
                    if a != free and (a != confined or (p, r)[axis] != level)
                ]
                assert rank(zeros) == rank([*zeros, diagonal]), (free, confined, axis, level)
                checks += 1
    assert len(parts) == 41 and checks == 72
    print("All 72 forbidden-color strip tests span the ordinary row on 41 integer partition columns.")


if __name__ == "__main__":
    main()

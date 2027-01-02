"""Classify the three coordinate partitions in the full-rank unmarked triangle.

Run under Python 3.10+ without external packages. A coordinate partition
records which of the four outside marks have identical projected lines.
"""

from functools import cache
from itertools import combinations, permutations, product


@cache
def partitions(mask):
    """Partition labelled bits by choosing the block of their least element."""
    if not mask:
        return ((),)
    pivot = mask & -mask
    available = mask ^ pivot
    subset = available
    result = []
    while True:
        block = pivot | subset
        result.extend((block,) + tail for tail in partitions(mask ^ block))
        if not subset:
            return tuple(result)
        subset = (subset - 1) & available


def canonical(rows):
    def renamed(block, perm):
        return sum(1 << new for old, new in enumerate(perm) if block & (1 << old))

    return min(
        tuple(sorted(tuple(sorted(renamed(block, perm) for block in row)) for row in rows))
        for perm in permutations(range(4))
    )


def kinds(labels):
    """Return the numbers of marked and triangular vertices, respectively."""
    return (labels >> 3).bit_count(), (labels & 7).bit_count()


def rank_table(rows):
    def coordinate(labels, i):
        if labels & (1 << i):
            return 2
        used = sum(bool(block & (labels >> 3)) for block in rows[i])
        return min(2, used)

    return [sum(coordinate(labels, i) for i in range(3)) for labels in range(128)]


def arm_tests():
    for anchor in range(128):
        complement = 127 ^ anchor
        used = complement
        while used:
            for arms in partitions(used):
                if len(arms) >= 2:
                    yield anchor, arms
            used = (used - 1) & complement


def satisfies_cuts(rows, tests):
    ranks = rank_table(rows)
    for labels in range(1, 128):
        marks, triangle = kinds(labels)
        if 5 * ranks[labels] - 3 * marks - triangle**2 < 8:
            return False
    for anchor, arms in tests:
        base = ranks[anchor]
        deltas = [ranks[anchor | arm] - base for arm in arms]
        if min(deltas) == 0:
            continue
        if any(ranks[anchor | a | b] != base + da + db
               for (a, da), (b, db) in combinations(zip(arms, deltas), 2)):
            continue
        required = 0
        for arm, delta in zip(arms, deltas):
            marks, triangle = kinds(arm)
            deficit = 8 - 5 * delta + 3 * marks + triangle**2
            required += max(0, (deficit + 1) // 2)
        marks, triangle = kinds(anchor)
        if required > 5 * base - 4 * marks - 3 * triangle:
            return False
    return True


def main():
    pairs = [sum(1 << i for i in pair) for pair in combinations(range(4), 2)]
    models = {
        canonical(rows) for rows in product(partitions(15), repeat=3)
        if all(any(block & pair == pair for row in rows for block in row) for pair in pairs)
    }
    tests = list(arm_tests())
    admissible = [rows for rows in sorted(models) if satisfies_cuts(rows, tests)]
    survivors = [rows for rows in admissible if all(len(row) > 1 for row in rows)]
    assert (len(models), len(tests), len(admissible)) == (25, 14820, 13)
    assert survivors == [
        ((1, 2, 12), (4, 11), (7, 8)),
        ((1, 14), (2, 13), (3, 12)),
        ((3, 12), (5, 10), (6, 9)),
    ]
    print(f"{len(models)} normalized intersecting patterns, {len(tests)} anchor and arm tests")
    print(f"{len(admissible)} pass the cut inequalities, {len(survivors)} have no constant coordinate")
    for rows in survivors:
        print(" | ".join("/".join("".join(c for i, c in enumerate("abcd") if block >> i & 1)
                                  for block in row) for row in rows))


if __name__ == "__main__":
    main()

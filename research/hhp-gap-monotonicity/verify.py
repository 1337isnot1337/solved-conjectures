"""Check the finite digit and tag calculations for the restricted-gap example."""

from itertools import combinations_with_replacement, product

ROWS = [
    ((0, 2, 7), (1, 8, 9)),
    ((0, 5, 7), (0, 8, 9)),
    ((0, 1, 4), (3, 6, 7)),
    ((0, 4, 6), (4, 0, 6)),
    ((0, 7), (5, 8, 9)),
    ((0, 2, 5, 7), (4, 8, 9)),
    ((0, 1, 8), (2, 1, 8)),
    ((0, 1, 8), (2, 1, 8)),
    ((0, 1, 11), (3, 6, 7)),
    ((0, 1, 11), (3, 6, 7)),
]


def check():
    patterns = []
    for i, (digits, partners) in enumerate(ROWS):
        pattern = {i, *partners}
        assert len(pattern) == 4 and 0 in digits and max(digits) > 0
        patterns.append(pattern)
        sums = {sum(z) for z in product(*(ROWS[j][0] for j in partners))}
        assert set(range(23)) <= {a + s for a in digits for s in sums}
        assert 2 * max(digits) + max(sums) <= 44
        forced = {(a, b) for a, b in product(digits, repeat=2) if 22 - a - b in sums}
        assert forced == {(a, a) for a in digits}
        print(i, sorted(sums), 2 * max(digits) + max(sums))

    assert patterns[2].isdisjoint(patterns[4])
    assert {0, 1}.isdisjoint(patterns[2])
    tags = [10**i for i in range(10)]
    for count in (5, 9):
        totals = [sum(xs) for xs in combinations_with_replacement(tags, count)]
        assert max(totals) < 10**10 and len(set(totals)) == len(totals)
        print(f"{count} tags: {len(totals)} distinct multiset sums")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()

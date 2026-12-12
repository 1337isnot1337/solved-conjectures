"""Check the finite digit and tag calculations for the restricted-gap example."""

from itertools import combinations, combinations_with_replacement, product

ROWS = [
    ((0, 2, 7), (1, 8, 9)),
    ((0, 5, 7), (0, 8, 9)),
    ((0, 1, 4), (3, 6, 7)),
    ((0, 4, 6), (4, 0, 6)),
    ((0, 7), (5, 8, 9)),
    ((0, 2, 5, 7), (4, 8, 9)),
    ((0, 1, 8), (2, 1, 9)),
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


def check_spectrum():
    m = 900
    u = (606, 285, 417, 332, 0, 681, 758, 849, 14, 347)
    v = (
        1858, 1537, 2773, 2028, 1042, 1723, 2565, 2414, 1967, 2633,
        4, 10, 136, 188, 214, 305, 308, 369, 491, 538, 563, 582, 714, 858,
    )
    indices = range(10)
    assert len(set(u)) == 10 and all(0 <= x < m for x in u)
    assert len({x % m for x in v}) == len(v) == 24 and min(v) > 0

    # List every match, including any match with a nonzero multiple of m lost.
    matches = set()
    for types in combinations_with_replacement(indices, 5):
        total = sum(u[j] for j in types)
        for value in v:
            if (total - value) % m == 0:
                assert total == value
                matches.add((value, types))
    expected = {
        (v[i], tuple(sorted((i, i, *partners))))
        for i, (_, partners) in enumerate(ROWS)
    }
    assert matches == expected and v[10] == 4
    print(f"{len(matches)} matching five-type multisets")

    patterns = []
    for p in combinations(indices, 4):
        columns = product(*(ROWS[j][0] for j in p))
        if set(range(23)) <= {sum(column) for column in columns}:
            patterns.append(p)
    print(f"{len(patterns)} admissible four-type patterns")
    for t, omissions, pool in [(0, 1, v), (1, 2, v[:16]), (2, 1, v), (5, 0, ())]:
        labels = set()
        for p in patterns:
            if t and 0 in p:
                continue
            other = [u[j] for j in indices if j not in p]
            for extra in combinations_with_replacement(other, t):
                labels.add((sum(u[j] for j in p) + sum(extra)) % m)
        omitted = {sum(w) % m for w in combinations(pool, omissions)}
        covered = {(a - b) % m for a in labels for b in omitted}
        assert covered == set(range(m))
        print(f"t={t}: {len(labels)} label sums, {len(omitted)} omission sums, "
              f"{len(covered)} differences")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
    check_spectrum()

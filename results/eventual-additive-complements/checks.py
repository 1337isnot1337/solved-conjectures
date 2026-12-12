"""Finite checks for the reflected triple count. No third-party packages."""
from collections import Counter


def prefixes(m, end):
    # Enumerate all labelled pairs through end, each containing zero.
    # At n >= m choose membership to bring the count of n to exactly 1.
    def extend(A, B, n):
        if n > end:
            yield A, B
            return
        count = sum(n - a in B for a in A)
        for add_a, add_b in ((0, 0), (1, 0), (0, 1), (1, 1)):
            if n < m or count + add_a + add_b == 1:
                yield from extend(A + (n,) * add_a, B + (n,) * add_b, n + 1)

    yield from extend((0,), (0,), 1)


def check_pair(A, B, m, through):
    counts = Counter(pairs=1)
    sums = Counter(a + b for a in A for b in B)
    assert all(sums[n] == 1 for n in range(m, through + 1))
    assert all(n < m or count == 1 for n, count in sums.items())
    D = Counter(a - b for a in A for b in B)
    F = {k: count - 1 for k, count in D.items() if count > 1}
    assert all(abs(k) < m for k in F)
    M = sum(F.values())
    counts["initial repeats"] += M > 0
    for x, y in zip(B, B[1:]):
        if y - x <= m or y - 1 > through:
            continue
        old = [b for b in B if b <= x]
        triples = Counter(a + b - c for a in A for b in old for c in B if c >= y)
        total = 0
        for s in range(m, y - x):
            counts["shifts"] += 1
            assert triples[s] == sum(D[s - b] - 1 for b in old)
            total += triples[s]
            counts["triples"] += triples[s]
            assert total <= M * sum(b <= s + m for b in B)
            if y + s <= through:
                new = sum(y <= c <= y + s for c in B)
                assert s - m + 1 <= total + new * sum(a <= s for a in A)
                counts["windows"] += 1
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization so the assertions execute")
    for m in (3, 5):
        totals = Counter()
        for A, B in prefixes(m, 24):
            # Crossing two representations in this box needs sums only through 24.
            small_a = [a for a in A if a <= 12]
            small_b = [b for b in B if b <= 12]
            totals.update(check_pair(small_a, small_b, m, 12))
        print(m, dict(totals))
    # A finite example where an old representation reaches a shift below the gap.
    case = check_pair([0, 2, 3, 7, 14], [0, 1, 3, 9], 4, 8)
    assert case["triples"] == 1
    print("Boundary example:", dict(case))

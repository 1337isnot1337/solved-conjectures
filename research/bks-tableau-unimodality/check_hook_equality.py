"""Optional exact checks of HOOK-EQUALITY.md. No search is used in its proof."""

from collections import Counter
from functools import cache
from math import gcd

from check_early import gap_sets
from check_thin import hooks, partitions


def predicted(a):
    """All gap sets giving equality, with n and n-1 both nongaps."""
    n = sum(a)
    if a[1] == 1:
        u, v = a[0] - 1, len(a) - 1
    elif a[1] == 2 and n == a[0] + len(a):
        u, v = a[0], len(a)
    else:
        return set()
    g = gcd(u, v)
    return {tuple(j for j in range(1, n - 1) if j % m)
            for m in range(2, g + 1) if g % m == 0}


@cache
def by_last(a):
    """Major-index counts by row of n, independent of the hook formula."""
    if a == (1,):
        return {0: Counter({0: 1})}
    n = sum(a)
    result = {}
    for i, length in enumerate(a):
        if i + 1 < len(a) and length == a[i + 1]:
            continue
        smaller = a[:i] + ((length - 1,) if length > 1 else ()) + a[i + 1:]
        out = result[i] = Counter()
        for old_row, counts in by_last(smaller).items():
            shift = n - 1 if old_row < i else 0
            for j, count in counts.items():
                out[j + shift] += count
    return result


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    pairs = equal = shapes = comparisons = sharp = 0
    for n in range(3, 23):
        gaps = [tuple(g) for g in gap_sets(n - 2) if g]
        for a in partitions(n, n):
            if a[0] == a[-1]:
                continue
            h = Counter(hooks(a))
            actual = set()
            for g in gaps:
                excess = sum(h[j] - 1 for j in g)
                assert excess >= 0, (a, g)
                if excess == 0:
                    actual.add(g)
            assert actual == predicted(a), (a, actual, predicted(a))
            pairs += len(gaps)
            equal += len(actual)
            if n < 7:
                continue
            f = sum(by_last(a).values(), Counter())
            start = min(f)
            cutoff = n - 4 + n % 2
            if actual:
                # The first bad gap set is the one with the smallest maximum.
                k = min(map(max, actual)) - 1
            else:
                k = n - 2
            assert k >= cutoff, (a, k)
            assert all(f[j] <= f[j + 1] for j in range(start, start + k)), a
            comparisons += k
            shapes += 1
            if a == ((n - 2, 1, 1) if n % 2 else (n - 2, 2)):
                assert f[start + cutoff] == f[start + cutoff + 1] + 1
                sharp += 1
    print("shape and gap set pairs", pairs, "equalities", equal)
    print("nonrectangles", shapes, "comparisons", comparisons, "sharp examples", sharp)


if __name__ == "__main__":
    main()

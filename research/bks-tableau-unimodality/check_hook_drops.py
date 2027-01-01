"""Independent tableau recurrence through size 24 for DROPS.md."""

from collections import Counter

from check_hook_equality import by_last
from check_thin import partitions


def transpose(a):
    return tuple(sum(x > j for x in a) for j in range(a[0]))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    shapes = comparisons = drops = 0
    for n in range(7, 25):
        witness = (n - 2, 1, 1) if n % 2 else (n - 2, 2)
        expected = {(a, n - 3 + n % 2, -1) for a in (witness, transpose(witness))}
        found = set()
        for a in partitions(n, n):
            if a[0] == a[-1]:
                continue
            counts = sum(by_last(a).values(), Counter())
            start = min(counts)
            assert start == sum(i * x for i, x in enumerate(a)), a
            for j in range(1, n - 1):
                diff = counts[start + j] - counts[start + j - 1]
                if diff < 0:
                    found.add((a, j, diff))
                comparisons += 1
            shapes += 1
        assert found == expected, (n, found, expected)
        drops += len(found)
    print("nonrectangles", shapes, "comparisons", comparisons, "drops", drops)


if __name__ == "__main__":
    main()

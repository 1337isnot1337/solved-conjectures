"""Finite tests of the order, clipping and direction rules of pivot-tree.md."""

from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import combinations_with_replacement
from random import Random


# Each block label has been scaled so K = 10. Numeric order increases
# from left to right, the reverse of time order in the argument.
K = 10
totals = Counter()


def check(labels, hi, active, rng=None):
    totals["lists"] += 1
    bins = [x // K for x in labels]
    count = Counter(bins)
    active = {i for i in active if count[bins[i]] > 1}
    remaining = active.copy()

    def remove(i, reason):
        if i in active:
            remaining.remove(i)
            totals[reason] += 1

    def recurse(lo, hi, start, end, first, second):
        # Donors occupy [start,end). First and second are, respectively,
        # the most recent inherited lower and upper test indices.
        width = hi - lo
        assert first < start <= end <= second
        if start < end:
            assert lo <= labels[start] <= labels[end - 1] <= hi
        if bisect_right(labels, lo) < bisect_left(labels, hi):
            assert start <= bisect_right(labels, lo)
            assert end >= bisect_left(labels, hi)
        live = [i for i in range(start, end) if i in active]
        if not live:
            return
        totals["nodes"] += 1
        if width <= 100 * K:
            if end - start >= 2:
                for i in live:
                    if i not in (start, end - 1):
                        assert start < i < end - 1
                        remove(i, "terminal")
                    else:
                        remove(i, "dropped")
            else:
                remove(live[0], "dropped")
            return

        def relative(i):
            return 100 * (labels[i] - lo)

        central = [i for i in live if 40 * width <= relative(i) <= 60 * width]
        if central:
            p = central[0] if rng is None else rng.choice(central)
            partners = [i for i in range(start, end) if i != p and bins[i] == bins[p]]
            assert partners
            a, b = sorted([p, partners[0] if rng is None else rng.choice(partners)])
            assert 25 * width <= relative(a) <= relative(b) <= 75 * width
            for i in range(a, b + 1):
                remove(i, "dropped" if i in (a, b) else "covered")
            totals["middle"] += 1
            recurse(lo, labels[a], start, a, first, a)
            recurse(labels[b], hi, b + 1, end, b, second)
            return

        totals["gap"] += 1
        for lower in (True, False):
            side = [i for i in live if (relative(i) < 40 * width) == lower]
            while side:
                p = side[-1] if lower else side[0]
                group = [i for i in range(start, end) if bins[i] == bins[p]]
                if len(group) == 1:
                    remove(p, "dropped")
                    totals["clipped"] += 1
                    side.remove(p)
                    assert not side
                    break
                if lower:
                    # The cut uses the first two representatives in
                    # chronological order on this later (lower) side.
                    a, b = group[-2:]
                    assert all(i <= b for i in side)
                    assert relative(b) <= 41 * width
                    remove(a, "dropped")
                    remove(b, "dropped")
                    recurse(lo, labels[a], start, a, first, a)
                else:
                    a, b = group[:2]
                    assert all(i >= a for i in side)
                    assert relative(a) >= 59 * width
                    remove(a, "dropped")
                    remove(b, "dropped")
                    recurse(labels[b], hi, b + 1, end, b, second)
                break

    recurse(0, hi, 0, len(labels), -1, len(labels))
    assert not remaining


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    grid = (0, 9, 1200, 1599, 1600, 2000, 2001, 2400, 2401, 4000)
    for n in range(1, 7):
        for labels in combinations_with_replacement(grid, n):
            check(labels, 4000, range(n))
    rng = Random(1531)
    for _ in range(1500):
        space = rng.choice((4000, 32000, 130000))
        labels = []
        for _ in range(1 + rng.randrange(48)):
            anchor = rng.randrange(space // K) * K
            labels.extend(anchor + rng.randrange(K) for _ in range(2 + rng.randrange(6)))
        labels.sort()
        check(labels, space, [i for i in range(len(labels)) if rng.random() < .6], rng)
    print(dict(sorted(totals.items())))


if __name__ == "__main__":
    main()

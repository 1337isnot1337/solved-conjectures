"""Finite checks of the collision counts and representation identities."""

from collections import Counter
from itertools import accumulate, product
from math import isqrt


def hofstadter(bound):
    """Mark every available sum as soon as its last term is chosen."""
    terms = [1, 2]
    sums = [0, 1, 3]
    available = {3}
    for n in range(3, bound + 1):
        if n in available:
            terms.append(n)
            sums.append(sums[-1] + n)
            for i in range(len(sums) - 3, -1, -1):
                total = sums[-1] - sums[i]
                if total > bound:
                    break
                available.add(total)
    return terms


def differences(a, b):
    return Counter(u - v for u, v in product(a, b))


def growth():
    terms = hofstadter(8192)
    assert terms[:20] == [1, 2, 3, 5, 6, 8, 10, 11, 14, 16,
                          17, 18, 19, 21, 22, 24, 25, 29, 30, 32]
    values = set(terms)
    sums = list(accumulate(terms, initial=0))
    windows = collisions = 0
    for x in range(128, 8193, 97):
        bands = {}
        for j, gap in enumerate(terms, start=1):
            if sums[j] > x:
                break
            if 3 * x <= 4 * sums[j]:
                step = 1 << (gap.bit_length() - 1)
                bands.setdefault(step, []).append(sums[j])
        for step, high in bands.items():
            for m in range(2, len(sums)):
                v = sums[m - 1]
                if 4 * v > x:
                    break
                low = sums[:m]
                cross = differences(high, low)
                assert set(cross) <= values
                assert min(cross) * 2 >= x and max(cross) <= x
                lag = v // step
                h = differences(high, high)
                small = {t: c for t, c in h.items() if 0 < t <= v}
                assert max(small.values(), default=0) <= lag
                assert sum(c * c for c in small.values()) <= len(high) * lag**2
                l = differences(low, low)
                repeats = sum(c * (c - 1) // 2 for c in cross.values())
                assert repeats == sum(c * l[t] for t, c in small.items())
                collisions += repeats
                windows += 1
    assert collisions
    print("Terms up to 8192, windows, repeated pairs:", len(terms), windows, collisions)


def representations(n, holes):
    """Enumerate representations independently by a sliding interval."""
    left = 1
    total = 0
    for right in range(1, n):
        if right in holes:
            continue
        total += right
        while total > n or left in holes:
            if left not in holes:
                total -= left
            left += 1
        if total == n:
            yield left, right


def omissions():
    counts = Counter()
    for d in (8, 16, 32, 64, 128):
        for q in range(d + 2, 2 * d):
            if any(q % p == 0 for p in range(2, isqrt(q) + 1)):
                continue
            n = d * q // 2
            h = q - d
            first = (q - d + 1) // 2
            assert list(representations(n, set())) == [(first, first + d - 1)]
            assert first <= h <= first + d - 1
            counts["ordinary"] += 1
            # Deleting d gives exact alignment. A distant deletion at n/2
            # always permits the two neighbors of n/2 to represent n.
            for holes in ({h}, {d}, {h, n // 2}, {h, h + 1, h + 2}):
                for u, v in representations(n, holes):
                    crossed = [w for w in holes if u <= w <= v]
                    assert crossed
                    w = max(crossed)
                    missing = sum(crossed)
                    length = v - u + 1
                    t = 2 * v + 1 - d - q
                    assert length * (u + v) == d * q + 2 * missing
                    assert (2 * u - 1)**2 - (q - d + t)**2 == 4 * d * t - 8 * missing
                    if 2 * missing < d:
                        assert d * t != 2 * missing
                        counts["small"] += 1
                    if d * t == 2 * missing:
                        counts["aligned"] += 1
                    if w > d:
                        counts["distant"] += 1
                    assert abs(d * q + 2 * missing - 2 * w * length) <= 2 * length**2
                    odd = length // (length & -length)
                    assert (q + 2 * missing * pow(d, -1, odd)) % odd == 0
                    counts["two-power part"] = max(counts["two-power part"], length // odd)
    assert counts["aligned"] and counts["distant"] and counts["small"]
    print("Representation checks:", dict(counts))


if __name__ == "__main__":
    growth()
    omissions()

"""Optional exact examples for QUADRATIC.md. None enter the proof."""

from collections import Counter

from check_early import differences, gap_sets
from check_thin import hooks


def examples():
    # The first shapes test a missing degree, a third row and the two cuts.
    shapes = [
        (251, 250),
        (251, 249, 1),
        (175, 129, 127, 70),
        (75,) * 4 + (68, 68, 60, 5),
        (44,) * 10 + (32, 29),
        (23,) * 13 + (22,) * 6 + (19,) * 3 + (13,),
        (35,) * 34 + (3,),
        tuple(range(47, 0, -1)),
        (1051, 1030),
    ]
    gaps = list(gap_sets(14))
    # At p = 71, also test a full interval, a sparse gap set,
    # and complements of truncated sets of multiples.
    gaps.extend([list(range(1, 72)), list(range(1, 36)) + [71]])
    gaps.extend([j for j in range(1, 72) if j % d] for d in range(2, 12))
    comparisons = 0
    for shape in shapes:
        n = sum(shape)
        m = n - max(shape[0], len(shape))
        h = Counter(hooks(shape))
        assert n >= 501 and min(n // 7, m) >= 71
        for g in gaps:
            loss = len(shape) == 2 and shape[0] - shape[1] + 1 in g
            assert sum(h[j] for j in g) >= 2 * len(g) - loss
        k = m * n // 1000
        # differences removes one numerator factor at every degree through k.
        # The hook formula stops at n, so cancel any extra factors above n.
        adjusted = h.copy()
        adjusted.update(range(n + 1, k + 1))
        assert min(differences(adjusted, k)) >= 0
        comparisons += k
    print("shape and gap set pairs", len(shapes) * len(gaps))
    print("tableau differences", comparisons)


def divisor_sums(limit, parts):
    values = [0] * (limit + 1)
    for h in parts:
        for i in range(h, limit + 1, h):
            values[i] += h
    return values


def square(b, i):
    return sum(b[j] * b[i - j] for j in range(1, i))


def transfers():
    count = 0
    for p, d in [(71, 0), (142, 2), (142, 71), (142, 142), (149, 0)]:
        limit = p * p // 20
        b = divisor_sums(limit, [h for h in range(2, limit + 1) if h != d])
        for j in range(1, p + 1):
            b[j] *= 2
        for i in range(p + 1, limit + 1):
            assert 5 * square(b, i) >= 6 * p * i * i
        a = [1] + [0] * limit
        for h in range(2, p + 1):
            if h != d:
                for k in range(h, limit + 1):
                    a[k] += a[k - h]
        for h in range(p + 1, limit + 1):
            for k in range(limit, h - 1, -1):
                a[k] -= a[k - h]
        for k in range(1, limit + 1):
            assert 4 * k * a[k] >= sum(b[i] * a[k - i] for i in range(1, k + 1))
        assert min(a) >= 0
        count += limit
    print("transfer coefficients", count)


def long_row():
    m = 1001
    n = 40 * m
    k = m * n // 1000
    # Test on both sides of the change in divisor estimates.
    t = m * m // 64
    b = divisor_sums(k, range(2, m + 1))
    for i in (m, 2 * m - 1, t - 1, t, t + 1, n, k):
        assert 2**18 * square(b, i) >= m * m * i
    # Test the comparison product with all 2m numerator degrees active.
    shifts = range(n - 2 * m + 1, n + 1)
    assert max(shifts) <= k < 2 * min(shifts)
    a = [1] + [0] * k
    for h in range(2, m + 1):
        for j in range(h, k + 1):
            a[j] += a[j - h]
    e = [0] * (k + 1)
    for s in shifts:
        for j in range(k, s - 1, -1):
            e[j] += s * a[j - s]
            a[j] -= a[j - s]
    # No two numerator shifts fit, so e is the exact subtraction here.
    assert all(j * a[j] >= e[j] >= 0 for j in range(1, k + 1))
    print("long-row coefficients", k)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    examples()
    transfers()
    long_row()

"""Check the convex Sidon array and the sliding joins using integer arithmetic."""

from heapq import merge
from math import isqrt


def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))


def parameters(d):
    assert prime(d) and d > 2
    return next(x for x in range(1000*d + 1, 2000*d) if prime(x))


def mark(d, p, k, j):
    return 2*p*p * (16*p * (6*d*k + k*k % d) + 16*(16*d + k)*j) + 2*p*j*j + j


def direct_differences(points):
    """Compare the sorted positive differences. No modular decomposition is used."""
    assert all(x < y for x, y in zip(points, points[1:]))

    def increasing_row(i):
        for j in range(i + 1, len(points)):
            yield points[j] - points[i]

    count = previous = 0
    for value in merge(*(increasing_row(i) for i in range(len(points) - 1))):
        assert value > previous, (value, previous)
        previous = value
        count += 1
    assert count == len(points) * (len(points) - 1) // 2
    return count


def cuts(d, p):
    """Find the crossing by comparing actual adjacent gaps, without using W."""
    starts = [0]
    ends = []
    for k in range(d - 1):
        b = 16 * (16*d + k)
        delta, rem = divmod(mark(d, p, k + 1, 0) - mark(d, p, k, 0), 2*p*p)
        assert rem == 0
        r = (delta - 1) // b
        assert 4*r > p and 2*(r + 1) < p

        def pairs(s):
            t = s + r
            x = mark(d, p, k, t)
            y = mark(d, p, k + 1, s)
            return x - mark(d, p, k, t - 1), y - x, mark(d, p, k + 1, s + 1) - y

        lo, hi = 0, p // 10
        while lo < hi:
            mid = (lo + hi) // 2
            left, link, _ = pairs(mid)
            if left < link:
                hi = mid
            else:
                lo = mid + 1
        s = lo
        left, link, right = pairs(s)
        assert 0 < left < link < right
        assert s > 0 and pairs(s - 1)[0] >= pairs(s - 1)[1]
        starts.append(s)
        ends.append(s + r)
    ends.append(p - 1)
    assert all(10*s < p and 4*t > p for s, t in zip(starts, ends))
    return list(zip(starts, ends))


def test(d, exhaustive=False):
    p = parameters(d)
    rows = cuts(d, p)
    size = sum(t - s + 1 for s, t in rows)
    assert 10*(size - 1) >= d*p
    last = mark(d, p, d - 1, p - 1) - mark(d, p, d - 1, p - 2)
    assert last < 273*d*2*p*p <= 2_200_000_000*d**3
    print("rows, columns, retained marks, maximum gap", d, p, size, last)
    if exhaustive:
        points = [mark(d, p, k, j) for k, (s, t) in enumerate(rows)
                  for j in range(s, t + 1)]
        gaps = [y - x for x, y in zip(points, points[1:])]
        assert all(0 < x < y for x, y in zip(gaps, gaps[1:]))
        assert max(gaps) == last
        print("distinct consecutive sums", direct_differences(points))


if __name__ == "__main__":
    # Distinct differences in the full array only require odd primes p > d.
    for d, p in [(3, 5), (5, 7), (7, 11), (11, 13), (13, 19), (19, 23)]:
        assert prime(d) and prime(p) and p > d > 2
        nodes = sorted(mark(d, p, k, j) for k in range(d) for j in range(p))
        print("full array, rows, columns, pairs", d, p, direct_differences(nodes))
    for d in (3, 5, 7, 11, 13, 17, 23, 47, 101, 251, 509, 1009):
        test(d, exhaustive=(d == 3))

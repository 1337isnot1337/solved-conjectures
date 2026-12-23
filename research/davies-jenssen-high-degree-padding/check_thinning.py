"""Exact checks for the triangle-free independent-set ratio. Python 3.10+."""

from fractions import Fraction as Q
from itertools import combinations


def verify_constants():
    x, z = Q(19, 200), Q(219, 200)
    c, b = Q(433, 80), Q(7, 80)

    def loss(d):
        return c + 7 * x + Q(d, 2) * (z ** (2 * d - 2) + 2 * x * z ** (d - 1))

    slack = [6 * z**d + b * 2**d - loss(d) for d in range(8)]
    assert min(slack) > 0 and b * 2**8 > loss(8)
    assert Q(9, 8) * z * z < 2
    assert 13 + c + b == Q(1480, 80)
    assert (1040 + 7 * 10) * 4 == 3 * 1480
    s = Q(1)
    for d in range(1, 27):
        s = (1 + d * (d - 1) * s) / (1 + d * d)
        assert s > Q(1, 10)
    print("Minimum low-degree slack", min(slack), "and s(26)", float(s))


def graphs(n):
    """All labelled triangle-free graphs, adding independent neighbourhoods."""
    if n == 0:
        yield []
        return
    for g in graphs(n - 1):
        for mask in range(1 << (n - 1)):
            if any(mask >> i & 1 and mask & a for i, a in enumerate(g)):
                continue
            yield [a | ((mask >> i & 1) << (n - 1)) for i, a in enumerate(g)] + [mask]


def check(g):
    n = len(g)
    edges = [(i, j) for i, j in combinations(range(n), 2) if g[i] >> j & 1]
    residual, degrees = {}, {}
    for m in range(1 << n):
        if any(m >> i & 1 and m >> j & 1 for i, j in edges):
            continue
        h = sum(1 << i for i in range(n) if not m & (g[i] | 1 << i))
        residual[m] = h
        degrees[m] = [(g[i] & h).bit_count() for i in range(n) if h >> i & 1]
    a = max(m.bit_count() for m in residual)
    mass = sum(m.bit_count() for m in residual)
    count = len(residual)
    assert sum(map(len, degrees.values())) == mass
    assert sum(2**d for row in degrees.values() for d in row) == n * count - mass
    assert 1480 * mass < (1040 * a + 7 * n) * count

    # Integrate deletion by brute force over all J contained in I.
    # Both calculations use the same integer scale, without floating point.
    scale = 200 ** (2 * n)
    direct_v = direct_e = predicted_v = upper_e = 0
    for m, ds in degrees.items():
        j = m
        while True:
            w = (
                181 ** j.bit_count()
                * 19 ** (m ^ j).bit_count()
                * 200 ** (2 * n - m.bit_count())
            )
            direct_v += w * len(degrees[j])
            direct_e += w * sum(degrees[j])  # twice the edge count
            if not j:
                break
            j = (j - 1) & m
        predicted_v += m.bit_count() * 19 * (scale // 200)
        for d in ds:
            predicted_v += 219**d * 200 ** (2 * n - d)
            if d:
                upper_e += d * (
                    219 ** (2 * d - 2) * 200 ** (2 * n - 2 * d + 2)
                    + 38 * 219 ** (d - 1) * 200 ** (2 * n - d)
                )
    assert predicted_v == direct_v and upper_e >= direct_e
    assert (
        13 * a * count * scale
        >= 13 * mass * 181 * (scale // 200) + 6 * direct_v - direct_e // 2
    )
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    verify_constants()
    sets = total = 0
    for n, expected in enumerate([1, 2, 7, 41, 388, 5789], 1):
        cnt = 0
        for g in graphs(n):
            cnt += 1
            sets += check(g)
        assert cnt == expected, (n, cnt)
        total += cnt
    print("Verified", total, "labelled triangle-free graphs,", sets, "independent sets.")

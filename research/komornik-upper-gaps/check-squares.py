"""Finite examples for square-pisot.md. Run with assertions enabled.

Use integer interval arithmetic to certify a net on [16,24] for three
square roots. A finite net is only an illustration of the gap argument.
"""

from math import isqrt

SCALE = 1 << 50


def root_bounds(coefficients):
    """Bracket the unique positive root of q^(2d) = sum c_i q^(2i)."""
    d = len(coefficients)

    def sign(t):
        return t ** (2 * d) - sum(
            c * t ** (2 * i) * SCALE ** (2 * (d - i))
            for i, c in enumerate(coefficients)
        )

    lo, hi = SCALE, 2 * SCALE
    assert sign(lo) < 0 < sign(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if sign(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def net(coefficients, m):
    lo, hi = root_bounds(coefficients)
    assert lo > SCALE and hi <= isqrt((m + 1) * SCALE**2) + 1
    # Powers, coefficients of the even and odd places, and sums are scaled.
    even, odd = [(0, 0)], [(0, 0)]
    lower = upper = SCALE
    i = 0
    while lower <= 25 * SCALE:
        digits = even if i % 2 == 0 else odd
        digits[:] = [
            (a + j * lower, b + j * upper)
            for a, b in digits
            for j in range(m + 1)
            if a + j * lower <= 25 * SCALE
        ]
        lower = lower * lo // SCALE
        upper = (upper * hi + SCALE - 1) // SCALE
        i += 1
    assert lower > 25 * SCALE
    sums = sorted(
        (a + c, b + d)
        for a, b in even
        for c, d in odd
        if 15 * SCALE <= a + c <= 25 * SCALE
    )
    # For each uncertain value in [a,b], [b-r,a+r] is safely covered.
    radius = SCALE // 8
    right = 16 * SCALE
    for a, b in sums:
        assert b - a < radius
        if b - radius <= right:
            right = max(right, a + radius)
    assert right >= 24 * SCALE
    print(f"digits 0..{m}, coefficients {coefficients}, {i} places: 1/8-net certified")


if __name__ == "__main__":
    net((1, 1), 1)     # golden ratio
    net((1, 1, 1), 1)  # tribonacci constant
    net((2, 2), 2)     # 1 + sqrt(3), a nonunit

"""Check the two-dimensional upper bound for singleton pencils."""

from fractions import Fraction as Q
from math import isqrt

SCALE = 1 << 32
THRESHOLD = Q(5179, 10000)
HALF = Q(1, 2)


def sqrt_bounds(value):
    scaled = value.numerator * SCALE * SCALE
    low = isqrt(scaled // value.denominator)
    high = low + (low * low * value.denominator < scaled)
    return Q(low, SCALE), Q(high, SCALE)


def upper(t_lo, t_hi, b_lo, b_hi, paired_heavier):
    """Upper numerator and lower denominator for this closed box."""
    degree = sqrt_bounds(2 * t_hi * b_hi * (1 - b_lo))[1]
    cross = 2 * t_hi * b_hi**2
    singleton_cap = b_hi * (1 - t_lo * b_lo) * HALF
    raw = t_hi * b_hi * degree + cross + singleton_cap

    if paired_heavier:
        mixed = (t_hi - HALF) * b_hi * degree + cross + b_hi * HALF
    else:
        mixed = t_hi * b_hi + cross + (HALF - t_lo) * b_hi * (1 - t_lo * b_lo)

    s = (1 + 2 * t_lo) * b_lo
    return min(raw, mixed), s * sqrt_bounds(s)[0]


def verify(t_min, t_max, paired_heavier):
    pending = [(t_min, t_max, 1 / (1 + t_max), Q(1), 0)]
    count = 0
    while pending:
        t_lo, t_hi, b_lo, b_hi, depth = pending.pop()
        b_lo = max(b_lo, 1 / (1 + t_hi))
        if b_lo > b_hi:
            continue

        numerator, denominator = upper(t_lo, t_hi, b_lo, b_hi, paired_heavier)
        if numerator < THRESHOLD * denominator:
            count += 1
            continue
        if depth == 30:
            raise ArithmeticError(f"Uncertified box {(t_lo, t_hi, b_lo, b_hi)}")

        if t_hi - t_lo > b_hi - b_lo:
            mid = (t_lo + t_hi) / 2
            pending.append((t_lo, mid, b_lo, b_hi, depth + 1))
            pending.append((mid, t_hi, b_lo, b_hi, depth + 1))
        else:
            mid = (b_lo + b_hi) / 2
            pending.append((t_lo, t_hi, b_lo, mid, depth + 1))
            pending.append((t_lo, t_hi, mid, b_hi, depth + 1))
    return count


if __name__ == "__main__":
    if not Q(729, 2720) < THRESHOLD**2 < Q(2209, 8232):
        raise ArithmeticError("Endpoint comparison failed")
    print(
        "Certified boxes:",
        verify(Q(7, 20), HALF, False),
        verify(HALF, Q(9, 11), True),
    )

"""Exact arithmetic and small allocation checks for AVOIDANCE.md.

These validate selected numerical steps only. They do not search for
counterexamples to Erdős 616 or verify the full mathematical proof.
"""

from fractions import Fraction as F
from itertools import product


def coefficients():
    """Check the two coefficient axes of homogeneous estimates."""
    t = 1500
    q0 = F("3.01")
    assert F(3 * t + 3, t - 2) <= q0
    assert F("3.01") * F("5.002") / t < F(".101") ** 2
    assert F(".101") + F("157.5") / t < F(1, 3) - F(1, t)
    assert F(24 * t + 3, t - 1) <= F("24.02")
    special = F("49.5") * F("24.02") + F("7.5") * 15 + 4 * 9
    assert special <= F("1337.5")
    assert F("1337.5") / 3 + 53 < 500

    for s, delta in ((1, 0), (0, 1)):
        # Section 3. The bounds before dropping p are affine in p.
        for p in (F(0), F(delta, 2)):
            w = 1 - p
            d = 3 * w + p
            v = 3 * delta + 3 * q0 * s + (1 + q0) * p
            signed = 4 * d + v - 6 * s + q0 * (3 * s + p)
            assert signed <= 15 * delta + F("24.06") * s
            assert F("1.5") * (w + d) + v <= 9 * delta + F("15.03") * s
            assert v <= F("5.005") * delta + F("9.03") * s
        bound = F("15.02") * delta + F("24.08") * s
        assert ((15 * delta + F("24.06") * s) * 1499 + 3 * delta
                <= 1498 * bound)
        score = 832 * delta + 1342 * s
        assert (F("49.5") * bound
                + F("7.5") * (9 * delta + F("15.03") * s)
                + 4 * (F("5.005") * delta + F("9.03") * s) <= score)
        assert F(score, 3) + 15 * delta <= 293 * delta + 448 * s

        # Exactly one oversized pair. Cancel its signed term.
        r = F(43, 76)
        assert (r * F("12.375") + (1 - r) * F("16.125")
                == r * F("49.5") / 2)
        first = F(score, 2) + (F("12.375") + 63) * delta
        second = (F("16.125") + 62) * delta + F("56.25")
        assert r * first + (1 - r) * second <= 338 * delta + 410 * s
        for miss in (19 * delta + 28 * s + F("9.5"), 12):
            assert F("7.5") * miss + 110 * delta <= 338 * delta + 410 * s

        # Section 4. Substitute both extremes for the two increments.
        for n in (0, 1):
            direct = s + (4 + 2 * n) * delta
            total = F("6.01") * s + (F("12.02") + 10 * n) * delta
            for alpha, beta in product((0, (1 + n) * delta), (0, delta)):
                gap = 2 * delta - (1 - n) * (alpha + beta)
                loss = delta - (1 - n) * alpha
                p1 = delta + gap + s + beta
                p2 = delta + gap + s + alpha + loss
                shared = (gap + F("5.01") * s + 4 * delta
                          + F("4.005") * alpha + F("2.005") * beta)
                assert max(p1, p2) <= direct
                assert max(p1, p2) + shared <= total
            assert 2 * s + 8 * delta <= total
            assert 4 * s + 14 * delta <= total + direct

        # Section 7. Coefficients with A=e=b=0.
        for n in (0, 1, 2):
            wc = F("12.02") * s + (F("24.04") + 10 * n) * delta
            wp = 2 * s + (8 + 2 * n) * delta
            m = F("4.5") * wc + wp + 24 * s + (29 + n) * delta
            assert m == 48 * n * delta + F("80.09") * s + F("145.18") * delta
    assert F("4.5") ** 2 + F("2.5") + 2 == F("24.75")
    assert F("4.5") + 1 + 2 == F("7.5")
    assert max(F("498.18"), F("490.09")) < 500
    assert (F("453.18") + F("528.09")) / 2 < 500
    assert F("528.09") < 1000
    print("Rational coefficient checks passed.")


def allocations():
    """Enumerate the cells of E1 intersect E2 for small t.

    The common part of the two trimmed pairs has size y. The remaining
    availability in the two sets inside E1 intersect E2 is h1,h2.
    A preferred X keeps the common part, up to its capacity, then covers
    the requests before using points outside the two sets.
    """
    count = 0
    for t in range(1, 6):
        for a, b, delta, x in product(range(t + 1), repeat=4):
            for y in range(min(t + x, 2 * t - max(a, b)) + 1):
                rem = t + x - y
                for h1 in range(max(t - a - delta - y, 0),
                                min(rem, 2 * t - a - y) + 1):
                    for h2 in range(max(t - b - delta - y, 0),
                                    min(rem - h1, 2 * t - b - y) + 1):
                        m = max(0, t - y)
                        if not m:
                            e, outside = y - t, 0
                        else:
                            req1, req2 = max(0, m - a), max(0, m - b)
                            options = ((max(0, req1 - k) + max(0, req2 - l),
                                        m - k - l)
                                       for k in range(min(h1, m) + 1)
                                       for l in range(min(h2, m - k) + 1)
                                       if m - k - l <= rem - h1 - h2)
                            e, outside = min(options)
                            assert e <= max(2 * delta, m - a - b)
                        assert e <= x + 2 * delta
                        assert outside <= min(a, b) + delta
                        count += 1
    print(f"Block allocation profiles checked: {count}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    coefficients()
    allocations()

"""Finite checks for SLOPE-SETS.md. Python 3.12, standard library.

No asymptotic prime law is being inferred from the tests.
"""
from fractions import Fraction as F
from itertools import combinations


def H(x):
    return x + x * x / 4


def reserve(points, t):
    block = tuple(p for p in points if 10 * p > 7 * t)
    return F(sum(block) + min(block) - t, t) if block else F(0)


def check_constants():
    # log(10/7) = 2 atanh(3/17). Omitted terms are positive.
    y = F(3, 17)
    log_low = 2 * (y + y ** 3 / 3)
    b = F(7, 10) * log_low + F(51, 800)
    assert b > F(5, 16)
    assert F(5, 12) - F(4, 3) * b < -F(1, 1000)

    # One explicit pair in the open region of strict decrease in (9).
    base = F(10**7 + 1, 10**7)
    k = F(667, 500)
    q = base ** k.denominator
    qk = base ** k.numerator
    d = q - 1
    assert F(4, 3) < k < 2 and 1 < q < F(10, 7)
    assert F(1, 4) + (k - 1) ** 2 / (2 - k) - k * b < -F(1, 2000)
    D = (qk - qk / q**2) / 8 + (qk / q - 1) ** 2 / (1 - qk / q**2)
    # Upper bound log(q) by q - 1.
    assert (D - (qk - 1) * b + (qk - 1) * d + qk * d**2 / 2) / d < -F(1, 3000)


def check_quadratic():
    # Test (7) without the asymptotic errors. A centered two-point
    # increment models the two moments after normalization by s.
    tests = 0
    for num, den in ((11, 10), (17, 13), (101, 100)):
        b = F(num, den)
        q = b**3
        qk = b**4
        slope = qk / q - 1
        curvature = 1 - qk / q**2
        xstar = 2 * slope / curvature
        variance = (1 - 1 / q**2) / 2
        D = (qk - qk / q**2) / 8 + slope**2 / curvature
        for x in [F(i, 8) for i in range(-8, 161)] + [xstar]:
            # A centered variable R with values 1 and -variance.
            mean = (variance * H(x / q + 1) + H(x / q - variance)) / (1 + variance)
            assert qk * mean - H(x) == D - curvature * (x - xstar)**2 / 4
            tests += 1
    return tests


def check_paths():
    # A log coordinate is an integer. The starting budget is the least
    # previous product log compatible with all required prefix lower bounds.
    states = [0, 0, 0]
    for t in range(10, 21):
        for s in range(t + 1, (10 * t - 1) // 7 + 1):
            grid = range((7 * t) // 10 + 1, s + 1)
            for count in range(len(grid) + 1):
                for points in combinations(grid, count):
                    old = [p for p in points if p <= t]
                    prior = max([t - sum(old)] + [p - sum(old[:i]) for i, p in enumerate(old)])
                    x = F(prior + sum(old) - t, t)
                    assert x >= reserve(old, t)
                    z = F(prior + sum(points) - s, s)
                    v = reserve(points, s)
                    d = F(s - t, t)
                    added = len(points) - len(old)
                    if any(10 * p > 7 * s for p in old):
                        assert z >= v
                        states[0] += 1
                    else:
                        assert z >= v - d and v <= added
                        states[1 if added else 2] += 1
                    assert H(z) - H(v) + d >= -d * added / 2
    assert all(states)
    return states


if __name__ == "__main__":
    assert __debug__, "run with assertions enabled"
    check_constants()
    print("Both strict signs and an explicit parameter pair passed.")
    print("Centered quadratic identities", check_quadratic())
    print("Prior, new and vacant first-selection cases", check_paths())

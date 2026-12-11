"""Exact arithmetic for selected steps in the large-index Goodman argument."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial


def koebe(j, n):
    return comb(n + j - 1, 2 * j - 1)


def inverse(j, k):
    return Q(k, j) * comb(2 * j, j - k)


def check_weights():
    cases = 0
    for n in range(3, 32):
        for k in range(1, n):
            alternating = 0
            previous = 0
            for p in range(k, n):
                weight = inverse(p, k) * koebe(p, n)
                alternating = weight - alternating
                expected = Q(
                    2 * k * factorial(n + p),
                    factorial(p + k) * factorial(p - k)
                    * factorial(n - p - 1) * (n * n - k * k),
                )
                assert alternating == expected
                assert previous / weight == Q(p * p - k * k, n * n - (p - 1) ** 2)
                previous = weight
                cases += 1
    return cases


def half_power(l, twice_alpha):
    return Q(twice_alpha, twice_alpha + 2 * l) * comb(twice_alpha + 2 * l, l)


def check_inverse():
    cases = 0
    for j in range(2, 34):
        for k in range(1, j):
            l = j - k
            terms = [half_power(i, 1) * half_power(l - i, 2 * k - 1)
                     for i in range(l + 1)]
            assert sum(terms) == inverse(j, k)
            ratio = terms[1] / inverse(j, k)
            assert ratio == (Q(2 * k - 1, 2 * k) * Q(2 * j, 2 * j - 3)
                             * Q(l * (j + k) * (j + k - 1),
                                 2 * j * (2 * j - 1) * (2 * j - 2)))
            assert ratio >= Q(j - k, 16 * j)
            cases += 1
    return cases


def compositions(n, j):
    if j == 1:
        yield (n,), n
        return
    for a in range(1, n - j + 2):
        for rest, weight in compositions(n - a, j - 1):
            yield (a,) + rest, a * weight


def check_splitting():
    cases = 0
    for n in range(4, 13):
        for p in range(3, min(7, n)):
            output = defaultdict(Q)
            shifted = defaultdict(Q)
            for parts, weight in compositions(n, p - 1):
                total = sum(i * i - 1 for i in parts)
                for slot, m in enumerate(parts):
                    if m == 1:
                        continue
                    pick = Q(weight * (m * m - 1), koebe(p - 1, n) * total)
                    for x in range(1, m):
                        a, b = max(x, m - x), min(x, m - x)
                        mass = pick * Q(6 * a * b, m**3 - m)
                        left, right = parts[:slot], parts[slot + 1:]
                        output[left + (a, b) + right] += mass
                        if a >= 2:
                            shifted[left + (a - 1, b + 1) + right] += mass
            assert sum(output.values()) == 1
            for parts, weight in compositions(n, p):
                pi = Q(weight, koebe(p, n))
                assert output[parts] <= 3 * pi
                assert shifted[parts] <= 6 * pi
                cases += 1
    return cases


def check_log(n, bound):
    # A partial sum below exp((bound-1)/2) already exceeds n.
    x = Q(bound - 1, 2)
    assert sum(x**k / factorial(k) for k in range(100)) > n


def check_cutoffs():
    check_log(10**17, 80)
    assert (1_600_000 * 80)**2 < Q(41, 100)**2 * 10**17
    for p, n, log_bound, limit in [
        (3, 10**13, 61, Q(17, 100)),
        (4, 64_000_000, 38, Q(3, 1000)),
        (5, 2000 * 5**3, 26, Q(41, 100)),
    ]:
        check_log(n, log_bound)
        upper = (Q(810 * p**3, n) + Q(864 * p**5, n**2)
                 + Q(108_000_000 * p**5 * log_bound, n**(p - 2)))
        if p >= 4:
            upper += Q(65_000_000 * p**8 * log_bound, n**4)
        assert upper < limit


if __name__ == "__main__":
    print("Alternating weights checked:", check_weights())
    print("Half-power comparisons checked:", check_inverse())
    print("Composition probabilities checked:", check_splitting())
    check_cutoffs()
    print("All four cutoff comparisons passed.")

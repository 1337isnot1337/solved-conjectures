#!/usr/bin/env python3
"""Supplementary rational checks for the Weetman proof. No external packages."""

from fractions import Fraction as Q


M = Q(31, 32)
CAP = Q(21, 100)


def coefficients(values):
    """Power coefficients from the values at 0 through the degree bound."""
    result = [Q(0)] * len(values)
    basis = [Q(1)]  # coefficients of binom(x, i)
    while values:
        for j, b in enumerate(basis):
            result[j] += b * values[0]
        values = [b - a for a, b in zip(values, values[1:])]
        i = len(basis) - 1
        basis = [(a - i * b) / (i + 1)
                 for a, b in zip([Q(0)] + basis, basis + [Q(0)])]
    return result


def verify_nonnegative(f, degree):
    """Use a known total degree bound and check every power coefficient."""
    xs = range(degree + 1)
    rows = [coefficients([f(Q(i), Q(j)) for i in xs]) for j in xs]
    coeffs = {(a, b): c for a, column in enumerate(zip(*rows))
              for b, c in enumerate(coefficients(list(column))) if c}
    assert coeffs[0, 0] > 0
    assert all(a + b <= degree and c > 0 for (a, b), c in coeffs.items())
    for x, y in [(Q(9), Q(10)), (Q(1, 3), Q(8, 5))]:
        assert f(x, y) == sum(c * x**a * y**b for (a, b), c in coeffs.items())
    return len(coeffs)


def neighborhood():
    # Map each interval to the nonnegative half-line. The upper endpoint
    # is checked as well. Degrees are at most four after clearing denominators.
    def gap(u):
        return (1 + 4 * u**2) * (1 - (u + u**2) / 2) - M

    for left, right in [(Q(0), Q(1, 4)), (Q(1, 4), Q(3, 4))]:
        def polynomial(x, _y):
            u = (left + right * x) / (1 + x)
            return (1 + x)**4 * gap(u)

        verify_nonnegative(polynomial, 4)
        assert gap(right) > 0

    def spectral(x, _y):
        u = x + Q(3, 4)
        return 1 + 4 * u**2 - M * (Q(21, 8) + Q(6, 5) * u**2)

    verify_nonnegative(spectral, 2)
    print("Both neighborhood estimates imply the factor 31/32.")


def radius():
    # q is 3, 4 or 5+x. For each, k = q(q+1)+y. Degree at most four.
    for start in (3, 4, 5):
        def polynomial(x, y):
            q = start + (x if start == 5 else Q(0))
            k = q * (q + 1) + y
            return (1 + CAP * k)**2 - (q - 1) * (k - q) / 2

        verify_nonnegative(polynomial, 4)
    print("The endpoint s satisfies (s-1)/k <= 21/100.")


def radial_obstruction():
    # An alternative to the monotonicity estimates in Section 5.
    # theta >= phi*q-1 > (161/100)*q-1, so x,y below are nonnegative.
    low = Q(161, 100)
    assert low > 1 and low**2 - low - 1 < 0
    for d in (Q(0), CAP):
        def polynomial(x, y):
            q = 3 + x
            t = low * q - 1 + y
            k = t**2 - (q - 2) * t + 1
            v = k * (k - q + 1) + 1
            growth = (q - 1) * (k - q) / 2
            # k*(k-t)^2 times M minus the RHS of (9), even after
            # dropping its negative -1/k term and setting (s-1)/k = d.
            return ((M + 2*d) * k * (k - t)**2
                    - t * (M*k + growth) * (k - t) - d * t**2 * v)

        # k, v and growth have degrees at most 2, 4 and 3 respectively.
        count = verify_nonnegative(polynomial, 6)
        assert count == 28
        print(f"At d = {d}, all {count} coefficients are positive.")

    # The gap is affine in d, hence positive throughout [0, CAP].
    upper = Q(33, 64) * Q(81, 50) + Q(31, 50) * CAP
    assert M - upper == Q(259, 80000)
    print(f"The written bound leaves a gap of {M - upper}.")


if __name__ == "__main__":
    neighborhood()
    radius()
    radial_obstruction()

"""Exact sign-flip moment identities and constants in the binary entropy estimate."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def gaussian_moment(n, mean, variance):
    return sum(
        comb(n, 2 * k) * prod(range(1, 2 * k, 2))
        * variance**k * mean ** (n - 2 * k)
        for k in range(n // 2 + 1)
    )


def check_sign_flip(frame, q, n):
    # Test f(Y) = (q dot Y)^n. Signal covariance is I, noise is diag(16/25,1).
    jumps = [dot(q, u) for u in frame]
    variance = F(16, 25) * q[0]**2 + q[1]**2
    observed, predicted = 0, 0
    for signs in product((-1, 1), repeat=len(frame)):
        mean = dot(jumps, signs)
        moments = [gaussian_moment(i, mean, variance) for i in range(n + 1)]
        signal = sum(u[0] * sign for u, sign in zip(frame, signs))
        observed += signal * moments[n] - n * q[0] * moments[n - 1]
        for jump, u, sign in zip(jumps, frame, signs):
            for k in range(2, n + 1):
                # Pair the Hermite term with f by Gaussian integration by parts.
                coefficient = F((-1)**(k + 1) * 2**(k - 1), factorial(k))
                derivative = factorial(n) // factorial(n - k)
                predicted += (u[0] * coefficient * sign**(k + 1) * jump**k
                              * derivative * moments[n - k])
    assert observed == predicted, (q, n, observed, predicted)


def main():
    frame = [(F(3, 5), 0), (0, F(3, 5)),
             (F(12, 25), F(16, 25)), (-F(16, 25), F(12, 25))]
    for i, j in product(range(2), repeat=2):
        assert sum(u[i] * u[j] for u in frame) == int(i == j)
    for q in [(1, 0), (1, 1), (F(-1, 2), F(2, 3))]:
        for n in range(1, 11):
            check_sign_flip(frame, q, n)
    t = F(49, 50)
    assert F(1, 2) / (1 - F(1, 12)) < F(3, 5)
    assert F(1, 6) / (1 - F(1, 20)) < F(1, 5)
    assert F(1, 100) < (t / 4)**3
    assert 2 + (F(12, 50) + F(16, 5) / t) / t**2 < 6
    assert 6**3 * F(1, 100)**2 < F(3, 10)**3
    print("30 rational Gaussian moment identities and five uniform margins passed")


if __name__ == "__main__":
    main()

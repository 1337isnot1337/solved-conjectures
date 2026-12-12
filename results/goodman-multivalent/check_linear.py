"""Check the finite comparisons in linear.md with exact rationals."""

from fractions import Fraction as Q
from math import comb

from check_quadratic import root_ceiling


def error(m, D):
    N = m - 1
    rho = Q(2 * N - 3, 2 * N + 1)
    h = 1 + 3 * rho**2 - Q(8, 3) * rho**2 * (1 - rho**2)
    C2 = rho ** (3 - 2 * N) * h / (8 * (1 - rho)**2 * (1 - rho**2)**2)
    S = sum(Q(1, 2 * i - 1) for i in range(1, N + 1))
    return (2 * N - 1 + 2 * root_ceiling(C2)
            + 2 * N * root_ceiling(S / (2 * N - 1))
            + Q(20, N * (2 * N - 1)) + 3 * root_ceiling(Q(N - 1))
            + N * root_ceiling(D * S**3))


def comparison(m):
    lam = Q(2, 3) + Q(12, m - 1)
    W = Q(m * (m**2 - 1), 6)
    D = 4 * m / (lam * W)
    a = 1 - D / 2
    t = max(Q(1, 3), Q(31, 10) - 2 * lam * a)
    L = 8 * lam * a
    assert 2 * lam * a >= Q(31, 10) - t
    assert 4 * lam * a**2 >= Q(31, 10) * t - 3
    assert L > t
    cost = (error(m, D) + t * error(m - 1, D)
            + Q(9, 2) * t * (m - 4) * L / (L - t))
    budget = lam * (W / 2 + 2 * a * (m - 2))
    assert cost < budget
    return cost / budget


def koebe(j, n):
    return comb(n + j - 1, 2 * j - 1)


def check_weights():
    # Test the composition count and the removal of the 2v term at Koebe.
    def inverse(j, k):
        return Q(k, j) * comb(2 * j, j - k)

    for p in range(2, 33):
        for k in range(1, p):
            tail = sum(inverse(i - 1, 1) * inverse(p - i, k)
                       for i in range(2, p - k + 1))
            if k > 1:
                tail += inverse(p - 1, k - 1)
            assert inverse(p, k) - 2 * inverse(p - 1, k) == tail
        for n in (p + 1, 20 * (p - 1), 20 * p):
            j = p - 1
            # Average sum of (two adjacent parts minus one).
            expected = 2 * n * Q(j, p) - j
            assert expected * koebe(p, n) == sum(
                j * (s - 1) * koebe(2, s)
                * (koebe(p - 2, n - s) if p > 2 else int(s == n))
                for s in range(2, n - p + 3))
            if n >= 20 * (p - 1):
                assert Q(2, 3) * expected + 12 * j <= 2 * (n - j)


if __name__ == "__main__":
    ratios = [(comparison(m), m) for m in range(11, 128)]
    worst, index = max(ratios)
    assert worst < 1
    print("117 strict comparisons. Largest rounded cost ratio at", index,
          "is at most", Q(int(worst * 1000) + 1, 1000))
    check_weights()
    print("Koebe and splitting checks passed through degree 32.")

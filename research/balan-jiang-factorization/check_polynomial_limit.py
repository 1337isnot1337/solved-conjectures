"""Rational checks of the identities in polynomial-limit.md."""

from fractions import Fraction as Q


def product(f, g):
    """Multiply Chebyshev expansions using the cosine addition law."""
    out = [Q(0)] * (len(f) + len(g) - 1)
    for j, a in enumerate(f):
        for k, b in enumerate(g):
            v = a * b * Q(1, 2)
            out[j + k] += v
            out[abs(j - k)] += v
    return out


def test_kernel(m):
    a = Q(1, m * m)
    z = 1 + 4 * a / (Q(1, 2) - a)
    values = [1, z]
    for _ in range(2, 4 * m + 1):
        values.append(2 * z * values[-1] - values[-2])
    f = [Q(1, m)] + [Q(2 * (m - j), m * m) for j in range(1, m)]
    assert product([m * m, -m * m], f) == [1] + [0] * (m - 1) + [-1]
    w = product([Q(1, 2)] * 2, product(f, f))
    exterior = (1 + z) / 2 * ((1 - values[m]) / (m * m * (1 - z))) ** 2
    assert exterior >= 1
    kernel = [1] + [2 * v for v in values[1:]]
    kw = product(kernel, w)
    for j in range(2 * m + 1):
        # Arcsine average is the constant Chebyshev coefficient.
        assert product(kw, [0] * j + [1])[0] == exterior * values[j]
    return 2 * m + 1


def test_shift(m, n):
    q = Q(m - 1, m + 1)
    z = [(1 - q) * q**j / (1 - q**n) for j in range(n)]
    assert min(z) > 0 and sum(z) == 1
    b = [sum(z[j] * z[(j - k) % n] for j in range(n)) for k in range(n)]
    assert sum(b) == 1 and min(b) > 0
    for k in range(n):
        assert z[k] - q * z[k - 1] == (1 - q) * (k == 0)
        assert b[k] == b[-k]
        lhs = (1 + q * q) * b[k] - q * (b[k - 1] + b[(k + 1) % n])
        assert lhs == (1 - q) ** 2 * (k == 0)
    assert 4 * q / (1 - q) ** 2 == m * m - 1


if __name__ == "__main__":
    degrees = (3, 4, 6, 9, 12)
    orders = (2, 3, 5, 8, 17)
    count = sum(test_kernel(m) for m in degrees)
    for m in degrees:
        for n in orders:
            test_shift(m, n)
    print(f"Passed {count} kernel identities and {len(degrees)*len(orders)} circulants.")

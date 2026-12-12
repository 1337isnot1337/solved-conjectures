"""Check the finite cyclotomic and congruence calculations for the quartic Salem family."""

from functools import cache


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def divide_monic(poly, divisor):
    """Quotient and remainder, with coefficients in ascending order."""
    remainder = trim(list(poly))
    quotient = [0] * max(0, len(remainder) - len(divisor) + 1)
    while len(remainder) >= len(divisor):
        offset = len(remainder) - len(divisor)
        coeff = remainder[-1]
        quotient[offset] = coeff
        for i, value in enumerate(divisor):
            remainder[offset + i] -= coeff * value
        trim(remainder)
    return trim(quotient), remainder


@cache
def cyclotomic(order):
    poly = [-1] + [0] * (order - 1) + [1]
    for d in range(1, order):
        if order % d == 0:
            poly, remainder = divide_monic(poly, cyclotomic(d))
            assert not remainder
    return poly


def candidates(limit):
    phi = list(range(limit))
    for p in range(2, limit):
        if phi[p] == p:
            for n in range(p, limit, p):
                phi[n] -= phi[n] // p
    return [q for q in range(1, limit) if max(0, phi[q] - 4) ** 2 <= 16 * q]


def torsion_table():
    # Clear denominators in the fourth power of the order bound at q = 10000.
    assert 2**4 * 10000 * 100**4 > 6**3 * 404**4
    orders = candidates(10000)
    assert len(orders) == 86
    matches = []
    for q in orders:
        divisor = cyclotomic(q)
        power = divide_monic([-1, 0, 0, -1, 1], divisor)[1]
        target = divide_monic([-1, 1, 0, 0, 1], divisor)[1]
        for m in range(q):
            if power == target:
                matches.append((q, m))
            power = divide_monic([0] + power, divisor)[1]
    assert matches == [(2, 1), (4, 0), (6, 5), (14, 11), (24, 17)]
    return matches


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            result[i + j] += u * v
    return trim(result)


def add(a, b, sign=1):
    result = list(a) + [0] * max(0, len(b) - len(a))
    for i, u in enumerate(b):
        result[i] += sign * u
    return trim(result)


def derivative(a):
    return trim([i * a[i] for i in range(1, len(a))])


def ramification_identity():
    f = [-1, 0, 0, -1, 1]
    reciprocal = f[::-1]
    derivative_part = add(multiply(derivative(f), reciprocal),
                          multiply(f, derivative(reciprocal)), -1)
    auxiliary = add(multiply(f, reciprocal), [0] + derivative_part)
    expected = [1, 1, 1]
    for _ in range(6):
        expected = multiply(expected, [-1, 1])
    # With these normalizations the leading coefficient of the auxiliary is -1.
    assert all(v % 5 == 0 for v in add(auxiliary, expected))
    m = 211
    num = add([0] * m + f, reciprocal)
    poly, rem = divide_monic(num, [1, 1])
    assert not rem
    assert sum(poly) == -1
    assert sum(c * (-1) ** i for i, c in enumerate(poly)) == m + 10
    mod_m = [-1] + [0] * (m - 1) + [1]
    mod_n = [-1] + [0] * (m + 2) + [1]
    assert divide_monic(num, mod_m)[1] == [0, -1, 0, -1]
    assert divide_monic([0] * 3 + num, mod_n)[1] == [-1] + [0] * 6 + [-1]


if __name__ == "__main__":
    print("Cyclotomic order and exponent residue:", torsion_table())
    ramification_identity()
    print("Verified the derivative factorization modulo five and the degree-214 endpoints.")

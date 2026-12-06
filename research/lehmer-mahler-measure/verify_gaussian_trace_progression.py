"""Check the finite certificates for the two splitting fields in each trace degree."""

from math import gcd, isqrt, lcm


BASE_DEGREE = 3677
RESIDUES = (
    (2, 73, 27, 11, 69, 72),
    (3, 13, 5, 4, 1, 9),
    (5, 61, 11, 49, 29, 58),
    (7, 113, 15, 32, 50, 106),
    (11, 89, 34, 57, 5, 39),
    (13, 157, 28, 79, 121, 101),
    (17, 137, 37, 39, 30, 56),
)


def is_prime(number):
    return number >= 2 and all(number % d for d in range(2, isqrt(number) + 1))


def value(n, a, x, modulus):
    return (pow(x, n, modulus) - a * pow(x, n - 1, modulus) + a * x + 1) % modulus


def derivative(n, a, x, modulus):
    return (n * pow(x, n - 1, modulus) - (n - 1) * a * pow(x, n - 2, modulus) + a) % modulus


def check_progression():
    n = BASE_DEGREE
    period = lcm(105, 37 * 36, *(q * (q - 1) for _, q, *_ in RESIDUES))
    assert is_prime(n) and gcd(n, period) == 1 and n % 105 == 2
    assert 16**20 < 19**19
    assert {p for p, *_ in RESIDUES} == {p for p in range(2, 19) if is_prime(p)}
    for p, q, i, r, slope, residue in RESIDUES:
        assert is_prime(q) and (q - 1) % (4 * p) == 0
        assert (i * i + 1) % q == 0
        assert value(n, 2 * i, r, q) == 0
        assert derivative(n, 2 * i, r, q) == slope != 0
        assert pow(r, (q - 1) // p, q) == residue != 1

    q, i = 37, 117
    a = 2 * i
    assert (i * i + 1) % q**2 == 0 and (1 + a * a) % q != 0
    assert (n - 1) * a % q != 0
    roots = [r for r in range(q) if ((n - 1) * (r - a) * (1 + a * r) + (1 + a * a) * r) % q == 0]
    assert roots == [2, 18]
    assert value(n, a, 2, q) != 0 and value(n, a, 18, q**2) == q
    assert derivative(n, a, 18, q) == 0
    print(f"Trace inertia and all seven primitive-unit obstructions checked for n = {n} modulo {period}.")


if __name__ == "__main__":
    check_progression()

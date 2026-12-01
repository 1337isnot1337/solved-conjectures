"""Check the ambient example's local counts using only exact integer operations."""
from itertools import product
from math import gcd, isqrt, prod

PREFIX = 42
EXCEPTIONAL = (29, 251, 1427, 3221)


def polynomial(coords):
    return PREFIX * sum(coords) + prod(coords) - 1


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def check_counts(ell):
    units = range(1, ell)
    direct = sum(polynomial(y) % ell == 0 for y in product(units, repeat=5))
    zero_coefficient = zero_rhs = intersection = 0
    for first in product(units, repeat=4):
        a = (PREFIX + prod(first)) % ell == 0
        b = (1 - PREFIX * sum(first)) % ell == 0
        zero_coefficient += a
        zero_rhs += b
        intersection += a and b
    assert direct == (ell - 1) ** 4 - zero_coefficient - zero_rhs + ell * intersection
    if PREFIX % ell:
        assert zero_coefficient == (ell - 1) ** 3
        assert zero_rhs == ((ell - 1) ** 4 - 1) // ell
    else:
        assert direct == (ell - 1) ** 4
    return direct


def main():
    assert all(prime(q) for q in EXCEPTIONAL)
    assert prod(EXCEPTIONAL) == 1 + 4 ** 4 * PREFIX ** 5
    for q in EXCEPTIONAL:
        v = pow(4 * PREFIX, -1, q*q)
        assert (PREFIX + pow(v, 4, q)) % q == 0
        assert polynomial((v,) * 5) % q == 0
        assert polynomial((v,) * 5) % (q*q) != 0
    for ell in (2, 3, 5, 7, 11, 13, 17):
        print(f"Prime {ell}, unit zeros {check_counts(ell)}")
    for modulus in (2**8 * 3**4 * 7, 43**3):
        if modulus % 43:
            y = (pow(43, -1, modulus), 1, -1, 1, -1)
        else:
            y = (pow(46, -1, modulus), 1, -1, 2, -2)
        assert all(gcd(value, modulus) == 1 for value in y)
        assert polynomial(y) % modulus == 0


if __name__ == "__main__":
    main()

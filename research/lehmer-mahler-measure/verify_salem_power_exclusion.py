"""Exact checks of the polynomial and residue-algebra certificates in PU1–PU5."""

from functools import reduce
from math import gcd, lcm

from verify_cyclotomic_root_sections import characteristic
from verify_quartic_salem_periods import add, cyclotomic, divide_monic, multiply, trim
from verify_tensor_geometry import QUARTIC, companion, matpow, substitute


def residue(poly, prime):
    return trim([x % prime for x in poly])


def check_frobenius_defect(seed, sign, prime):
    """Return the content and verify a fixed power congruence in the residue algebra."""
    reciprocal = [sign * value for value in reversed(seed)]
    numerator = add(
        multiply(reduce(multiply, [reciprocal] * prime), substitute(seed, prime)),
        multiply(reduce(multiply, [seed] * prime), substitute(reciprocal, prime)),
        sign=-1,
    )
    assert all(x % prime == 0 for x in numerator)
    defect = [x // prime for x in numerator]
    content = reduce(gcd, defect)
    polynomial = residue(defect, prime)
    assert polynomial
    first_unit = next(i for i, c in enumerate(polynomial) if c)
    polynomial = polynomial[first_unit:]
    inverse = pow(polynomial[-1], -1, prime)
    modulus = residue([inverse * x for x in polynomial], prime)
    degree = len(modulus) - 1
    if degree:
        # All residue field degrees are at most degree. A p-power kills nilpotents.
        nilpotent_exponent = 1
        while nilpotent_exponent < degree:
            nilpotent_exponent *= prime
        exponent = nilpotent_exponent * lcm(*(prime**i - 1 for i in range(1, degree + 1)))
        power = [1]
        for bit in bin(exponent)[2:]:
            power = multiply(power, power)
            if bit == "1":
                power = [0] + power
            power = residue(divide_monic(power, modulus)[1], prime)
        assert power == [1]
    return content


def main():
    seeds = [
        [-2, 1], [-1, -1, 1], [-1, -1, 0, 1],
        [-1, 0, -1, 1], [-1, 0, 0, -1, 1], [-1, 0, 0, 0, -1, 1],
    ]
    assert multiply(cyclotomic(6), seeds[2]) == seeds[-1]
    for prime, expected in ((2, [3, 1, 1, 1, 1, 1]),
                            (3, [2, 2, 1, 1, 1, 1]),
                            (5, [6, 2, 1, 1, 1, 1])):
        for sign in (-1, 1):
            contents = [check_frobenius_defect(f, sign, prime) for f in seeds]
            target = [1] * 6 if (prime, sign) == (2, -1) else expected
            assert contents == target
            assert all(c % prime for c in contents)

    # Characteristic polynomials at prime powers, including a coprime cofactor.
    matrix = companion(QUARTIC)
    for prime in (2, 3, 5):
        for exponent in range(1, 4):
            modulus = prime**exponent
            higher = characteristic(matpow(matrix, 7 * modulus))
            lower = characteristic(matpow(matrix, 7 * modulus // prime))
            assert all((a - b) % modulus == 0 for a, b in zip(higher, lower))

    # At the first HS5 index an exact torsion witness obstructs local cubing.
    sparse = add([0] * 314 + [-2, 1], [-1, 2])
    assert divide_monic(sparse, cyclotomic(157))[1] == [-3, 3]
    assert 6**6 * 21 < 10 * 7**6
    print("36 Frobenius defects and residue-algebra powers, 9 matrix congruences, "
          "and the cubic witness passed.")


if __name__ == "__main__":
    main()

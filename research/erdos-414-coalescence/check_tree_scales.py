"""Exact checks of the simultaneous divisor identities in trees-into-squares.md."""

from math import gcd, isqrt, prod


COLUMNS = (
    ((53, 59, 67, 251), (101, 293, 1777)),
    ((61, 71, 97, 163), (151, 569, 797)),
    ((73, 79, 131, 193), (311, 631, 743)),
)
ROWS = ((1, 3, 4), (4, 1, 2), (2, 4, 3))


def assign_exponents(row):
    exponents = {}
    for (denominator, numerator), target in zip(COLUMNS, row, strict=True):
        a = prod(denominator)
        for prime in numerator[:2]:
            exponents[prime] = a - 1
        rest = numerator[2:]
        for k, prime in enumerate(rest, start=len(rest)):
            exponents[prime] = 2 * k - 1
        for k, prime in enumerate(denominator[:target - 1], start=1):
            exponents[prime] = 2 * k - 1
        rest = denominator[target - 1:]
        for k, prime in enumerate(rest, start=len(rest)):
            exponents[prime] = 2 * k - 1
    return exponents


def scaled_divisor_count(exponents, scale):
    return prod(exponent + 1 + 2 * (scale % prime == 0)
                for prime, exponent in exponents.items())


def main():
    primes = [p for denominator, numerator in COLUMNS for p in denominator + numerator]
    assert len(primes) == len(set(primes))
    assert all(p > 2 and all(p % k for k in range(2, isqrt(p) + 1)) for p in primes)
    assert all(prod(numerator) == prod(denominator) + 2
               for denominator, numerator in COLUMNS)
    baseline = prod(prod(denominator) for denominator, _ in COLUMNS)
    checks = 0
    for row in ROWS:
        exponents = assign_exponents(row)
        base, remainder = divmod(scaled_divisor_count(exponents, baseline), baseline**2)
        assert remainder == 0 and gcd(base, prod(primes)) == 1
        for target, (denominator, numerator) in zip(row, COLUMNS, strict=True):
            scale = baseline // prod(denominator) * prod(numerator)
            count = scaled_divisor_count(exponents, scale)
            assert target * count == base * scale**2
            for e, tau_e_squared in ((1, 1), (2, 3)):
                auxiliary_multiplier = 7
                increment = count * tau_e_squared * e**2 * auxiliary_multiplier * target
                assert increment == (e * scale)**2 * tau_e_squared * base * auxiliary_multiplier
                checks += 1
    print(f"{checks} scaled edge identities passed")


if __name__ == "__main__":
    main()

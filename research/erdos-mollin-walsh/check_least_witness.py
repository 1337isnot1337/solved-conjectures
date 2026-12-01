"""Reproduce the finite prime tests in the least-witness construction for x=4."""
from math import prod

from check_simultaneous_pell import factors


def pell_power(base, exponent, d, modulus):
    def multiply(u, v):
        a, b = u
        c, e = v
        return (a * c + d * b * e) % modulus, (a * e + b * c) % modulus

    value = (1, 0)
    while exponent:
        if exponent % 2:
            value = multiply(value, base)
        base = multiply(base, base)
        exponent //= 2
    return value


def allowed(q, d):
    return q != 2 and (d % q == 0 or pow(-d, (q - 1) // 2, q) == 1)


def occurs_in_an_allowed_index(p, d, unit):
    if p == 2 or d % p == 0:
        return False
    symbol = 1 if pow(d, (p - 1) // 2, p) == 1 else -1
    order = p - symbol
    for q in factors(order):
        while order % q == 0 and pell_power(unit, order // q, d, p) == (1, 0):
            order //= q
    assert pell_power(unit, order, d, p) == (1, 0)
    return order % 8 == 4 and all(allowed(q, d) for q in factors(order // 4))


def main():
    unit, d = (4, 1), 15
    for cutoff in (100, 1000, 10000):
        primes = [p for p in range(3, cutoff + 1, 2) if factors(p) == {p: 1}]
        selected = [p for p in primes if occurs_in_an_allowed_index(p, d, unit)]
        seed = d
        while seed < cutoff:
            seed *= d
        k = seed * prod(selected)
        assert pell_power(unit, k, d, d)[1] == 0
        assert pell_power(unit, k, d, 4)[0] == 0
        for p in primes:
            n = pell_power(unit, k, d, p * p)[0]
            assert n % p != 0 or n == 0
        print(f"cutoff {cutoff}: {len(selected)} selected primes, index has {k.bit_length()} bits")


if __name__ == "__main__":
    main()

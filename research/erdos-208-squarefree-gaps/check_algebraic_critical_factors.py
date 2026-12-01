"""Test Hensel lifts and the cubic valuation in small extension rings."""

from itertools import product
from math import lcm
from random import Random


def integer_value(poly, value):
    result = 0
    for coefficient in reversed(poly):
        result = result*value+coefficient
    return result


def check_lifts(prime, phi, checks):
    degree = len(phi)-1
    modulus = prime**4
    zero = (0,)*degree
    one = (1,)+(0,)*(degree-1)
    t = (0, 1)+(0,)*(degree-2)

    def multiply(left, right):
        powers = [0]*(2*degree-1)
        for i, lhs in enumerate(left):
            for j, rhs in enumerate(right):
                powers[i+j] += lhs*rhs
        for i in range(len(powers)-1, degree-1, -1):
            for j, coefficient in enumerate(phi[:-1]):
                powers[i-degree+j] -= powers[i]*coefficient
        return tuple(c % modulus for c in powers[:degree])

    def evaluate(poly, value):
        result = zero
        for coefficient in reversed(poly):
            result = multiply(result, value)
            result = ((result[0]+coefficient) % modulus,)+result[1:]
        return result

    derivative = evaluate([i*c for i, c in enumerate(phi) if i], t)
    inverse = next(x for x in product(range(prime), repeat=degree)
                   if tuple(c % prime for c in multiply(derivative, x)) == one)

    def lift(poly):
        value = t
        for level in (1, 2, 3):
            power = prime**level
            error = evaluate(poly, value)
            assert all(c % power == 0 for c in error)
            correction = multiply(inverse, tuple(c//power for c in error))
            value = tuple(a-power*(b % prime) for a, b in zip(value, correction))
        assert evaluate(poly, value) == zero
        return value

    rng = Random(208+prime+degree)
    for _ in range(checks):
        g1 = [c+prime*rng.randint(-prime, prime) for c in phi[:-1]]+[1]
        g2 = [c+prime*rng.randint(-prime, prime) for c in phi[:-1]]+[1]
        if all((a-b) % (prime*prime) == 0 for a, b in zip(g1, g2)):
            g2[0] += prime
        r, s = lift(g1), lift(g2)
        assert r != s
        assert all((x-y) % prime == 0 for x, y in zip(r, s))
        deriv = [0]*(2*degree+1)
        for i, a in enumerate(g1):
            for j, b in enumerate(g2):
                deriv[i+j] += a*b
        scale = lcm(*range(1, len(deriv)+1))
        f = [0]+[c*(scale//i) for i, c in enumerate(deriv, 1)]
        difference = [a-b for a, b in zip(evaluate(f, r), evaluate(f, s))]
        assert all(c % prime**3 == 0 for c in difference)
        assert any(c % prime**4 != 0 for c in difference)


def main():
    for p in (11, 13, 17):
        for d in (2, 3):
            polys = [coeffs+(1,) for coeffs in product(range(p), repeat=d)
                     if all(integer_value(coeffs+(1,), a) % p for a in range(p))]
            expected = (p*p-p)//2 if d == 2 else (p**3-p)//3
            assert len(polys) == expected
            for phi in polys[:8]:
                check_lifts(p, phi, 15)
    print('720 exact lifts and sharp cubic valuations, plus six irreducible-polynomial counts')


if __name__ == "__main__":
    main()

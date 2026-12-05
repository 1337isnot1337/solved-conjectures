"""Exact primitive index decomposition, local depths, and Coxeter multiplicities."""

from functools import lru_cache
from itertools import combinations
from math import prod

from verify_prime_time_power_order_growth import index, prime, valuation
from verify_residue_quotient_orders import divisors, finite_order


def evaluate(coeffs, x):
    return sum(c * x ** i for i, c in enumerate(coeffs))


def roots_at_precision(poly, p, exponent):
    roots = [a for a in range(p) if evaluate(poly, a) % p == 0]
    derivative = [i * c for i, c in enumerate(poly) if i]
    assert all(evaluate(derivative, a) % p for a in roots)
    modulus = p
    for _ in range(1, exponent):
        roots = [a + modulus * ((-(evaluate(poly, a) // modulus)
                 * pow(evaluate(derivative, a), -1, p)) % p) for a in roots]
        modulus *= p
    return roots, modulus


def check_indices(poly):
    @lru_cache(maxsize=None)
    def native(n):
        return index(poly, n)

    @lru_cache(maxsize=None)
    def primitive(n):
        if n == 1:
            return 1
        factor = prod(primitive(k) for k in divisors(n) if k < n)
        quotient, remainder = divmod(native(n), factor)
        assert not remainder and quotient > 0
        return quotient

    divisions = 0
    for j in range(1, 13):
        for q in (13, 17, 19, 23):
            assert native(q*j) == native(j) * prod(primitive(q*m) for m in divisors(j))
            assert valuation(native(q*j) // native(j), q) <= (len(poly)-1)*(len(poly)-2)//2
            divisions += 1
    comparisons = positive = 0
    for p in range(3, 350):
        if not prime(p):
            continue
        if sum(evaluate(poly, a) % p == 0 for a in range(p)) != len(poly) - 1:
            continue
        for n in range(2, 46):
            if n % p == 0:
                continue
            depth = valuation(primitive(n), p)
            lifted, modulus = roots_at_precision(poly, p, depth + 1)
            local = 0
            for x, y in combinations(lifted, 2):
                if finite_order(x * pow(y, -1, p) % p, p) != n:
                    continue
                difference = (pow(x, n, modulus) - pow(y, n, modulus)) % modulus
                assert difference != 0
                local += valuation(difference, p)
            assert local == depth
            comparisons += 1
            positive += depth > 0
    assert positive
    return divisions, comparisons, positive


def trim(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def gcd_degree(first, second, p):
    a, b = trim([c % p for c in first]), trim([c % p for c in second])
    while b:
        inverse = pow(b[-1], -1, p)
        while len(a) >= len(b):
            shift, quotient = len(a) - len(b), a[-1] * inverse % p
            for j, c in enumerate(b):
                a[shift + j] = (a[shift + j] - quotient * c) % p
            trim(a)
        a, b = b, a
    return len(a) - 1


def check_coxeter():
    rotations = derivatives = 0
    for j in range(8, 44):
        coeffs = [-1, 0, 1, 1] + [0] * j
        coeffs[j], coeffs[j+1], coeffs[j+3] = -1, -1, 1
        for p in (2, 3, 5, 7, 11, 13, 17, 23):
            derivative = [i*c for i, c in enumerate(coeffs) if i]
            assert gcd_degree(coeffs, derivative, p) <= 6
            derivatives += 1
            for xi in range(2, p):
                rotated = [c * pow(xi, i, p) for i, c in enumerate(coeffs)]
                assert gcd_degree(coeffs, rotated, p) <= 6
                rotations += 1
    return derivatives, rotations


if __name__ == "__main__":
    for poly in ([1, -3, 1], [1, -2, 0, -2, 1]):
        print("Index splittings, local depths, positive depths:", check_indices(poly))
    print("Coxeter derivative and rotation tests:", check_coxeter())

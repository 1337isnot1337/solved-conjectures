from math import gcd

# (A, B) for each elliptic quotient and its 2-isogenous curve.
DESCENTS = (
    (0, 1175, True, {1, 47}),
    (0, -4700, False, {1, -47}),
    (0, 235, True, {1, 235}),
    (0, -940, False, {1, -235}),
    (235, 11045, False, {1, 5}),
    (-470, 11045, True, {1, 5}),
)


def permits_primitive_pair(a, b, d, prime, modulus):
    squares = {value**2 % modulus for value in range(modulus)}
    pairs = [(value, 1) for value in range(modulus)]
    pairs += [(1, value) for value in range(0, modulus, prime)]
    return any(
        (d * m**4 + a * m**2 * n**2 + (b // d) * n**4) % modulus in squares
        for m, n in pairs
    )


def descent_candidates(a, b, exclude_negative):
    if exclude_negative:
        assert b > 0 and (a <= 0 or a*a < 4*b)
    divisors = [
        d for d in range(1, abs(b) + 1)
        if b % d == 0 and all(d % (p*p) for p in (2, 5, 47))
    ]
    signed = divisors if exclude_negative else divisors + [-d for d in divisors]
    return {
        d for d in signed
        if permits_primitive_pair(a, b, d, 2, 32)
        and permits_primitive_pair(a, b, d, 5, 25)
    }


def elliptic_order(a, b, prime):
    return 1 + sum(
        (y*y - x * (x*x + a*x + b)) % prime == 0
        for x in range(prime) for y in range(prime)
    )


for a, b, exclude_negative, expected in DESCENTS:
    assert descent_candidates(a, b, exclude_negative) == expected

elliptic_quotients = [(a, b) for a, b, _, _ in DESCENTS[::2]]
for prime, expected in [(3, [4, 4, 6]), (7, [8, 8, 10]), (13, [10, 20, 10])]:
    assert [elliptic_order(a, b, prime) for a, b in elliptic_quotients] == expected
assert gcd(96, 640, 2000) == 16
print("Six descent candidate sets and three finite-field point-count vectors verified.")

"""Exact examples for the Borwein–Choi radial and moment tests."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd


@cache
def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def orders(n):
    if n == 1:
        yield ()
    for p in divisors(n):
        if len(divisors(p)) == 2:
            for tail in orders(n // p):
                yield (p,) + tail


def words(n):
    for primes in orders(n):
        for signs in product((1, -1), repeat=len(primes) - 1):
            p = (1,)
            for b, eps in zip(primes, (1,) + signs):
                p = tuple(eps**j * a for j in range(b) for a in p)
            yield p


def square_root(d, m):
    c = [1]
    for j in range(1, m + 1):
        a = sum((-1)**i * d[i] * d[2*j-i] for i in range(2*j + 1))
        b = sum(c[i] * c[j-i] for i in range(1, j))
        assert (a - b) % 2 == 0
        c.append((a - b) // 2)
    assert sum(c) == 0
    return c


def invert(bit, odd):
    h = {}
    for e in divisors(odd):
        h[e] = bit(e) - sum(x for f, x in h.items() if e % f == 0)
    return {e: x for e, x in h.items() if x}


def check(p):
    n = len(p)
    m = n // 2
    odd = n // (n & -n)
    d = [b-a for a, b in zip((0,) + p, p + (0,))]
    if d[odd] or not any(d[1::2]):
        return False
    h = invert(lambda e: int(bool(d[e])), odd)
    c = square_root(d, m)
    lower = [sum(c[:j+1]) for j in range(m)]
    for i in range(n + 1):
        bit = int(bool(d[gcd(i, odd)]))
        assert d[i]**2 == 4*bit + (0 if i % 2 else c[i//2]**2)
    for x, y in [(1, 2), (2, 3)]:
        lhs = sum(a*a*x**(2*j)*y**(n-2*j) for j, a in enumerate(c))
        lhs -= sum(a*a*(-x)**j*y**(n-j) for j, a in enumerate(d))
        psi = sum(b * Fraction(x**e, y**e + x**e) for e, b in h.items())
        assert psi > 0 and lhs == 4*(y**n - x**n)*psi

    # Newton sums of D from the coefficients alone.
    s = [0]
    for j in range(1, 2*odd):
        s.append(-j*d[j] - sum(d[i] * s[j-i] for i in range(1, j)))
    assert all(a % 2 == 0 for a in s[1::2])
    r = [a//2 for a in s[1::2]]
    nonzero = [(j, a) for j, a in enumerate(c) if a]
    power = 0
    for shift in range(odd):
        t = [sum(a*r[(k-shift-j) % odd] for j, a in nonzero if j <= k)
             for k in range(m)]
        assert all(sum(a*r[(k-shift-j) % odd] for j, a in nonzero) == 0
                   for k in range(m, m + odd))
        energy = sum(a*a for a in t)
        power += energy
        if shift == 0:
            assert energy == -m*sum(e*b for e, b in h.items())
            assert 2*sum(a*b for a, b in zip(t, lower)) == sum(b*b for b in lower)-m
    # Orthogonality identifies sum r^2 / odd with sum phi(d) z_d^2.
    assert power == m*sum(a*a for a in r)
    return True


def rejected(a, b, c):
    length = a*b*c
    assert gcd(a, b) == gcd(a*b, c) == 1
    active = (a, b, c, length)
    h = invert(lambda e: sum(e % d == 0 for d in active) % 2, length)
    assert h[length] == 3
    assert 2*sum(e*abs(v) for e, v in h.items() if e < length) <= 3*length
    u = 21*length
    assert sum(e*v for e, v in h.items()) + u - 3*u < 0
    # At q = (length-1)/length, q^length < 1/2. The extra
    # positive term at u is less than 2^-21. Drop the negative one.
    bound = Fraction(1, 2**21)
    for e, v in h.items():
        numerator = (length-1)**e
        bound += v*Fraction(numerator, length**e + numerator)
    assert bound < 0


if __name__ == "__main__":
    count = 0
    for n in range(2, 121, 2):
        count += sum(check(p) for p in set(words(n)))
    triples = [(11, 13, 17), (13, 15, 17), (17, 19, 21)]
    for triple in triples:
        rejected(*triple)
    print(count, "distinct even-parity words with odd changes")
    print(len(triples), "masks excluded at rational radii")

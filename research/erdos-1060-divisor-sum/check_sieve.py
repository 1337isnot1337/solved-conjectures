"""Exact finite checks for SIEVE.md. Only the Python standard library is used."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm, prod


def require(condition):
    if not condition:
        raise ArithmeticError("failed a sieve or reconstruction check")


def primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - p * p) // p + 1)
    return [n for n in range(2, limit + 1) if sieve[n]]


def norm(u, v, b):
    return u * u + b * u * v + v * v


def inverse_roots(x, b):
    ps = primes(x)
    allowed = set(ps)
    direct = set()
    for q in ps:
        if q <= 5:
            continue
        for p in ps:
            if p >= q:
                break
            if norm(p, 1, b) % q == 0:
                direct.add((p, q))
    via_norm = set()
    for v in range(1, 2 * isqrt(x) + 3):
        for u in range(-2 * v, 2 * v + 1):
            q = norm(u, v, b)
            if q <= 5 or q not in allowed:
                continue
            require(gcd(u, v) == 1 and 3 * v * v <= 4 * q <= 28 * v * v)
            if v == 1:
                p = u % q
            else:
                k = -pow(u, -1, v) % v
                p, rem = divmod(u + k * q, v)
                require(rem == 0 and 0 < p < q and 0 < k < v)
            require(norm(p, 1, b) % q == 0)
            if p in allowed:
                via_norm.add((p, q))
    require(direct == via_norm)
    for p, q in direct:
        seen = {}
        found = False
        for i, j in product(range(isqrt(q) + 1), repeat=2):
            t = (i - p * j) % q
            if t not in seen:
                seen[t] = (i, j)
                continue
            u, v = i - seen[t][0], j - seen[t][1]
            if abs(u) > abs(v):
                u, v = -b * u - v, u
            if v < 0:
                u, v = -u, -v
            require(norm(u, v, b) == q and (u - p * v) % q == 0 and abs(u) <= 2 * v)
            found = True
            break
        require(found)
    return len(direct)


def local_fraction(b, ell):
    nu = sum(norm(i, 1, b) % ell == 0 for i in range(ell))
    require(nu == (2 if ell % (4 if b == 0 else 3) == 1 else 0))
    expected = Q(ell * nu + ell - nu, ell * ell)
    for v in range(1, ell):
        observed = 0
        for u, k in product(range(ell), repeat=2):
            f = norm(u, v, b)
            observed += f * (u + k * f) % ell == 0
        require(Q(observed, ell * ell) == expected)
    return expected


def weights(b):
    ps = primes(43)[2:]
    fractions = {p: local_fraction(b, p) for p in ps}
    values = {}
    for mask in range(1 << len(ps)):
        factors = [p for i, p in enumerate(ps) if (mask >> i) & 1]
        d = prod(factors)
        values[d] = (prod((fractions[p] for p in factors), start=Q(1)),
                     prod((fractions[p] / (1 - fractions[p]) for p in factors), start=Q(1)),
                     (-1)**len(factors))
    for cutoff in (1, 5, 10, 29, 44, 225, 600):
        short = {d: v for d, v in values.items() if d <= cutoff}
        total = sum(w for g, w, mu in short.values())
        coef = {d: sum(values[t // d][2] * mu * w for t, (a, w, mu) in short.items()
                       if t % d == 0) / (g * total) for d, (g, _, _) in short.items()}
        require(coef[1] == 1 and max(map(abs, coef.values())) == 1)
        lhs = sum(cd * ce * values[lcm(d, e)][0] for d, cd in coef.items() for e, ce in coef.items())
        require(lhs == 1 / total)
    return sum(p - 1 for p in ps), len(values)


def sigma(p, e):
    return (p**(e + 1) - 1) // (p - 1)


def reconstruct(limit):
    ps = primes(limit)
    factors = [[] for _ in range(limit + 1)]
    for p in ps:
        for n in range(p, limit + 1, p):
            t, e = n, 0
            while t % p == 0:
                t //= p
                e += 1
            factors[n].append((p, e))
    fibers = defaultdict(list)
    for n in range(1, limit + 1):
        fibers[n * prod(sigma(p, e) for p, e in factors[n])].append(n)
    def least_larger(p, e):
        value = sigma(p, e)
        for q in ps:
            if q * q > value:
                break
            if value % q == 0 and q > p:
                return q
            while value % q == 0:
                value //= q
        return value if value > p else limit + 1

    active_from = {pair: least_larger(*pair) for pair in set().union(*(
        factors[n] for group in fibers.values() if len(group) > 1 for n in group
    ))}
    collisions = 0
    checked = 0
    for group in fibers.values():
        if len(group) < 2:
            continue
        collisions += 1
        for x in (3, 5, 10, 31, 100, limit):
            records = set()
            for n in group:
                code = []
                for p, e in factors[n]:
                    s = sigma(p, e)
                    if p > x or active_from[p, e] <= x:
                        code.append((p, e))
                    if e in (1, 2, 3, 5):
                        require(s == {1: p + 1, 2: norm(p, 1, 1),
                                      3: (p + 1) * norm(p, 1, 0),
                                      5: (p + 1) * norm(p, 1, 1) * norm(p, 1, -1)}[e])
                require(tuple(code) not in records)
                records.add(tuple(code))
                checked += 1
    return collisions, checked


if __name__ == "__main__":
    for b in (-1, 0, 1):
        print("b, prime pairs through 10000, (local tests, divisors):", b,
              inverse_roots(10000, b), weights(b))
    print("Collision groups and records through input 50000:", reconstruct(50000))

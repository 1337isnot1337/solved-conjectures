"""Finite checks for RATIOS.md. Standard library only, no floating point."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import gcd, prod


def require(test, data):
    if not test:
        raise AssertionError(data)


@cache
def divisors(n):
    return tuple(i for i in range(1, n + 1) if n % i == 0)


@cache
def primes(n):
    return tuple(i for i in divisors(n) if len(divisors(i)) == 2)


def supported(n, R):
    c = 1
    for p in primes(R):
        while n % p == 0:
            c *= p
            n //= p
    return c


def f(r, x):
    return (x % r if r % 2 else x // r) % 2


def translated(r, x, v):
    return f(r, x * pow(v, -1, r if r % 2 else 2 * r))


def pair_table(a, b, N):
    # Positive solutions, enumerated separately from the residue formula.
    r = [0] * (2 * N + 1)
    for i in range(a, 2 * N + 1, a):
        for n in range(i + b, 2 * N + 1, b):
            r[n] += 1
    for n in range(1, 2 * N + 1):
        r[n] += (n % b == 0) * ((n - 1) // a)
        r[n] += (n % a == 0) * ((n - 1) // b)
        r[n] %= 2
    r[0] = r[2 * N]
    return r


def formula(a, b, n):
    d = gcd(a, b)
    if n % d:
        return 0
    m, u, v = n // d, a // d, b // d
    return (translated(u, m, v) ^ ((m % v == 0) * f(u, m))
            ^ translated(v, m, u) ^ ((m % u == 0) * f(v, m)))


def boxes(R):
    # These give every sum. In the mixed case changing an increment or
    # the base by R flips an even number of values.
    if R & (R - 1) == 0:
        yield (1, 1 + R)
        return
    for k in range(1, R):
        if gcd(k, R) != 1:
            continue
        choices = []
        for p in primes(R):
            step = R // p
            if p > 2 and R % 2 == 0:
                step *= 2  # preserve the extra two-adic digit
            choices.append([s * step for s in range(1, p)
                            if (k + s * step) % p])
        for steps in product(*choices):
            box = [k]
            for step in steps:
                box += [x + step for x in box]
            yield tuple(box)


@cache
def witness(R):
    for z in boxes(R):
        if sum(f(R, x) for x in z) % 2:
            return z
    return None


def lift(N, R, x):
    # Fix the prime coordinates outside R, and lift the two values at
    # each prime of R separately, including the extra digit at two.
    y = 0
    for p in primes(2 * N):
        pe = supported(2 * N, p)
        m = 2 * N // pe
        if R % p:
            v = 1
        else:
            v = x % supported(2 * R, p)
        y += v * m * pow(m, -1, pe)
    return y % (2 * N)


def check_edge(N, R, a, b, K):
    # Test (3) and the two endpoints of (4), including annihilation of
    # terms at proper periods. Exclude only strict multiples of R.
    d = gcd(a, b)
    if any(q % R == 0 and q != R for q in (a // d, b // d)):
        return 0
    edge = R in (a // d, b // d)
    count = 0
    for t in divisors(N):
        c = supported(t, R)
        unit = t // c
        mod = R if R % 2 else 2 * R
        z = witness(R)
        ys = tuple(lift(N, R, k * pow(unit, -1, mod)) for k in z)
        lhs = sum(K[t * y % (2 * N)] for y in ys) % 2
        rhs = 0
        if edge and supported(d, R) == c:
            e = b if a // d == R else a
            for w, v in [(d, e), (e, d)]:
                if t % w == 0:
                    rhs ^= sum(translated(R, k, v // c) for k in z) % 2
        require(lhs == rhs, ('projection', N, R, a, b, t, lhs, rhs))
        count += 1
    return count


def main():
    tested = 0
    for R in range(2, 1001):
        if R % 4 == 2 and R > 2:
            continue
        require((witness(R) is None) == (R in (12, 60)), ('box', R))
        tested += 1

    D = prod(p - 3 for p in (5, 7, 11, 13, 17, 19, 23, 29))
    require(4 * D * 2**16 > (6 * 5**8 + 5 * 2**8)**2, 'union bound')
    points = projections = masks = obstructions = 0
    for N in range(2, 91):
        active = divisors(N)[1:-1]
        pairs = {}
        ratios = {a // gcd(a, b) for a in active for b in active
                  if a % b and b % a}
        for a, b in combinations(active, 2):
            if b % a == 0:
                continue
            table = pair_table(a, b, N)
            residual = {}
            defect = 0
            for n in range(1, 2 * N + 1):
                g = gcd(n, 2 * N)
                v = table[n] ^ formula(a, b, n)
                require(residual.setdefault(g, v) == v, ('pair', N, a, b, n))
                defect |= (table[n] ^ table[g]) << n
                points += 1
            pairs[a, b] = defect
            for R in ratios:
                if (R % 4 != 2 or R == 2) and R not in (12, 60):
                    projections += check_edge(N, R, a, b, table)

        for bits in range(1 << len(active)):
            chosen = [d for i, d in enumerate(active) if bits >> i & 1]
            degrees = defaultdict(Counter)
            defect = 0
            for a, b in combinations(chosen, 2):
                if (a, b) not in pairs:
                    continue
                defect ^= pairs[a, b]
                d = gcd(a, b)
                degrees[a // d].update((d, b))
                degrees[b // d].update((d, a))
            forbidden = False
            for R, deg in degrees.items():
                if any(v != R and v % R == 0 for v in degrees):
                    continue
                if R & (R - 1) == 0:
                    forbidden |= any(x % 2 for x in deg.values())
                elif R % 4 != 2 and R not in (12, 60):
                    forbidden |= 1 in deg.values()
            if forbidden:
                require(defect, ('degree', N, chosen))
                obstructions += 1
            masks += 1
    print('Moduli tested through 1000:', tested)
    print('Pair positions, projections:', points, projections)
    print('Masks through length 90 and masks excluded by degrees:', masks, obstructions)


if __name__ == '__main__':
    main()

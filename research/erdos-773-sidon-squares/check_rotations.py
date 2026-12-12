"""Exact finite checks for the long-run collision argument. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd


def check_volumes(p, width):
    # A point in the union is of the form (a/p^(width-1), b).
    # Distinguish its norm residue at exactly the precision needed.
    modulus = p**width
    counts = Counter()
    for a, b in product(range(modulus), repeat=2):
        if any(a % (p**(width-1-j)) == 0 and b % (p**j) == 0
               for j in range(width)):
            counts[(a*b // (modulus//p)) % p] += 1
    for t in range(p):
        volume = Q(counts[t], p*modulus)
        expected = Q(width*(p-1), p*p) + (Q(1, p) if t == 0 else 0)
        if volume != expected:
            raise AssertionError((p, width, t, volume, expected))
    return modulus**2


def check_weights():
    # Distributions on pairs of square residues need not factor.
    mod = 5*13
    squares = sorted({i*i % mod for i in range(mod)})
    weight = [Q(1) for _ in range(mod)]
    lower = Q(1)
    for p, width in [(5, 9), (13, 10)]:
        for t in range(0, mod, p):
            weight[t] /= 1 + Q(p, (p-1)*width)
        lower *= 1-Q(4, p*width)+(1-Q(4, width))*Q(p-1, (p+1)**2)
    checked = 0
    for subset in combinations(squares, 3):
        for masses in [(1, 1, 1), (1, 2, 4)]:
            counts = Counter()
            for i, j in product(range(3), repeat=2):
                counts[(subset[i]+subset[j]) % mod] += masses[i]*masses[j]
            energy = mod*sum(weight[t]*n*n for t, n in counts.items())
            if energy < lower*sum(masses)**4:
                raise AssertionError((subset, masses, energy))
            checked += 1
    return checked


def ratio(x, y, s, t):
    """Return (s+it)/(x+iy) for equal norms, with one positive denominator."""
    a, b, c = x*s+y*t, x*t-y*s, x*x+y*y
    d = gcd(a, b, c)
    return a//d, b//d, c//d


def check_lifts(roots):
    # Compare the Gaussian parametrization with direct equal-norm pairs.
    circles = defaultdict(list)
    for x, y in combinations(sorted(roots), 2):
        circles[x*x+y*y].append((x, y))
    direct = Counter()
    for pairs in circles.values():
        for first, second in product(pairs, repeat=2):
            if first != second:
                direct[ratio(*first, *second)] += 1

    rotations = set()
    total = 0
    for u, v in product(range(1, 14), range(-13, 14)):
        norm = u*u + v*v
        if v == 0 or norm % 2 == 0 or gcd(u, v) != 1:
            continue
        key = ratio(u, -v, u, v)
        if key in rotations:
            raise AssertionError(key)
        rotations.add(key)
        bound = 2*max(roots)//max(u, abs(v)) + 1
        found = 0
        for a, b in product(range(-bound, bound+1), repeat=2):
            x, y, s, t = u*a+v*b, u*b-v*a, u*a-v*b, u*b+v*a
            if x < y and s < t and all(n in roots for n in (x, y, s, t)):
                if len({x, y, s, t}) != 4 or ratio(x, y, s, t) != key:
                    raise AssertionError((u, v, a, b))
                found += 1
        if found != direct[key]:
            raise AssertionError((key, found, direct[key]))
        total += found
    return len(rotations), total


if __name__ == '__main__':
    samples = sum(check_volumes(p, j) for p, j in [(5, 2), (5, 3), (5, 4), (13, 2)])
    print(f'{samples:,} local samples and {check_weights():,} weighted laws passed.')
    for roots in [set(range(1, 181)),
                  {n for n in range(1, 221) if n % 5 in {0, 1, 2} and not 56 < n < 75},
                  {n for n in range(1, 222) if (n % 13 + n//95) % 4 < 3}]:
        number, count = check_lifts(roots)
        print(f'{len(roots)} roots, {number} rotations, {count} ordered collisions.')

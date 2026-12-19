"""Exact checks for the congruences and crossings in the large-prime note."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random


def residue_test():
    count = 0
    for a, b in combinations(range(3, 27, 2), 2):
        if gcd(a, b) != 1:
            continue
        # Compare with actual positive lattice points, including several wraps.
        end = 4 * a * b
        ways = [0] * end
        for i in range(a, end, a):
            for n in range(i + b, end, b):
                ways[n] += 1
        for n in range(1, end, 2):
            if gcd(n, a * b) != 1:
                continue
            u = (pow(b, -1, a) * n) % a
            v = (pow(a, -1, b) * n) % b
            assert 1 + (n - b * u - a * v) // (a * b) == ways[n]
            # The sign of sin(2 pi z) equals (-1)^floor(2z) off the zeros.
            f = 2 * ((pow(2 * b, -1, a) * n) % a) // a
            g = 2 * ((pow(2 * a, -1, b) * n) % b) // b
            assert (f, g) == (u % 2, v % 2)
            assert (f + g - ways[n]) % 2 == 0
            count += 1
    return count


def graph_test():
    count = 0
    for m in (105, 315, 1155):
        vertices = [a for a in range(3, m, 2) if m % a == 0]
        for mask in range(1 << len(vertices)):
            active = [a for j, a in enumerate(vertices) if (mask >> j) & 1]
            pairs = [(a, b) for a in active for b in active if gcd(a, b) == 1]
            if not pairs:
                continue
            largest = max(a for a, b in pairs)
            angles = Counter()
            for a, b in pairs:
                u = pow(2 * b, -1, a)
                z = Fraction(min(u, a - u), a)
                angles[z] += 1
            survivors = [z for z, n in angles.items() if n % 2]
            assert survivors
            assert max(z.denominator for z in survivors) == largest
            count += 1
    return count


def centered(x):
    v = x % 1
    return v if v < Fraction(1, 2) else v - 1


def prime_divisors(n):
    return [p for p in range(2, n + 1) if n % p == 0
            and all(p % j for j in range(2, p))]


def crossing_test():
    # Generate related phases, including nonprimitive relations and prime-power
    # extensions. The asymptotic prime-size bound is unnecessary for this test.
    rng = Random(58)
    first = together = conditioned = 0
    for _ in range(600):
        base = rng.choice((35, 45, 55, 63, 65, 77, 105, 121, 143, 175))
        u = rng.randrange(2, 10)
        v = rng.choice((-1, 1)) * rng.randrange(1, u)
        j = rng.choice([i for i in range(1, base) if gcd(i, base) == 1])
        x = Fraction(j, base)
        y = ((v * x + rng.randrange(u)) / u) % 1
        if y.denominator % 2 == 0 or y in (0, x, 1 - x):
            continue
        d = x.denominator
        D = lcm(d, y.denominator)
        # The short-relation argument requires small displacements.
        possible = []
        for t in range(1, D):
            delta = centered(x * t)
            if 0 < delta < Fraction(1, 4 * u):
                if u * centered(y * t) == v * delta:
                    possible.append(t)
        if not possible:
            continue
        t = rng.choice(possible)
        X = 2 * centered(x * t) * d
        U, V = u // gcd(u, v), v // gcd(u, v)
        q = prime_divisors(U)[0]
        totals, doubles = Counter(), Counter()
        for k in range(D):
            if gcd(k * (k + t), D) != 1:
                continue
            a = (-2 * k * x.numerator) % d
            crossed = int(2 * k * x) != int(2 * (k + t) * x - 2 * (t * x // 1))
            assert crossed == (0 < a < X)
            if not crossed:
                continue
            first += 1
            totals[a] += 1
            h = 2 * k * y
            step = 2 * centered(t * y)
            if h // 1 == (h + step) // 1:
                continue
            together += 1
            c = (h // 1 + (step > 0)) - h
            assert U * c == V * Fraction(a, d)
            assert c.denominator == y.denominator
            doubles[a] += 1
        for a in totals:
            if a % q:
                conditioned += 1
                if D % q:
                    assert not doubles[a]
                else:
                    assert doubles[a] * (q - 2) <= totals[a]
    assert together > 0 and conditioned > 0
    return first, together, conditioned


def orthogonality_test():
    # Exact constant-term count for the product of the two finite kernels.
    count = 0
    for D in (25, 35, 77, 101):
        for i in range(2, (D + 1) // 2):
            for B in range(2, 8):
                if any((s + i * t) % D == 0
                       for s in range(-B, B + 1) for t in range(-B, B + 1)
                       if s or t):
                    continue
                residues = Counter((2 * (s + i * t)) % D for s in range(B) for t in range(B))
                assert sum(n**2 for n in residues.values()) == B**2
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the arithmetic checks.")
    print("Positive representation and sine tests", residue_test())
    print("Nonempty coprimality graphs", graph_test())
    print("First crossings, joint crossings, conditioned classes", *crossing_test())
    print("Two-kernel constant terms", orthogonality_test())

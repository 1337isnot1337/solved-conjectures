"""Finite arithmetic checks for SLICE.md. Run with Python 3.12."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt


def require(truth):
    if not truth:
        raise AssertionError


def one_dimensional_intersection(r, t, j):
    """Integrate 1(||r theta||, ||t theta|| <= 1/J) exactly."""
    events = Counter()
    for k in (abs(r), abs(t)):
        for i in range(k + 1):
            start = max(Fraction(0), Fraction(i * j - 1, k * j))
            end = min(Fraction(1), Fraction(i * j + 1, k * j))
            events[start] += 1
            events[end] -= 1
    active = 0
    result = Fraction(0)
    last = 0
    for location, change in sorted(events.items()):
        if active == 2:
            result += location - last
        active += change
        last = location
    require(active == 0)
    return result


def rotations():
    cases = 0
    for j in (3, 5, 9, 31):
        for r in range(1, 25):
            for t in range(-30, 31):
                if not t:
                    continue
                h = max(abs(r), abs(t)) // gcd(r, t)
                actual = one_dimensional_intersection(r, t, j) ** 3
                upper = (Fraction(2, j) * (Fraction(2, j) + Fraction(1, h))) ** 3
                require(actual <= upper)
                cases += 1
    return cases


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def dot(a, h):
    return sum(i * j for i, j in zip(a, h, strict=True))


def sub(a, b):
    return tuple(i - j for i, j in zip(a, b, strict=True))


def grid():
    # Two equal prime gaps and a rotation under which the four primes agree.
    primes = (68749, 113233, 76163, 120647)
    length, q0, j, modulus = 176, 67000, 64, 337
    require(all(q0 < p <= 2 * q0 and prime(p) for p in primes))
    require(primes[1] - primes[0] == primes[3] - primes[2])
    require(all(p % modulus == 1 for p in primes))
    origins = (0, 0) + (7 * (primes[0] - primes[2]),) * 2
    base = dict(zip(primes, origins, strict=True))
    rows = {p: [x + n * p for n in range(-length // 2, length // 2)]
            for p, x in base.items()}
    union = set().union(*rows.values())
    require(max(union) - min(union) < q0 * q0)
    theta = (1, 7, 49)

    def phase(n):
        return tuple(n * v % modulus for v in theta)

    def cube(n):
        return tuple(i * j // modulus for i in phase(n))

    def distance(n):
        return max(min(t, modulus - t) for t in phase(n))

    for p, row in rows.items():
        require(all(distance(n * p) * j >= modulus for n in range(1, length + 1)))
        require(len({cube(x) for x in row}) == length)

    points = tuple(product(range(2), repeat=2))
    maps = {}
    for p, row in rows.items():
        # Compute the candidates in the three prescribed cubes directly.
        candidates = [(x, h) for x in row[length // 3:2 * length // 3]
                      for h in permutations((7, 14))
                      if (cube(x), cube(p * h[0]), cube(p * h[1])) ==
                      (cube(0), cube(7), cube(14))]
        require(candidates == [(base[p], (7, 14))])
        x, h = candidates[0]
        maps[p] = {a: x + p * dot(a, h) for a in points}
        require(set(maps[p].values()) <= set(rows[p]))

    count = Counter()
    for a, b in permutations(points, 2):
        differences = {maps[p][b] - maps[p][a] for p in primes}
        require(0 not in differences and len(differences) == len(primes))
        for c in points:
            if c == a:
                continue
            u, v = sub(b, a), sub(c, a)
            dependent = u[0] * v[1] == u[1] * v[0]
            direct = Counter()
            by_center = Counter()
            for p, q in permutations(primes, 2):
                if maps[p][a] != maps[q][a]:
                    continue
                x, y, z = maps[p][a], maps[p][b], maps[q][c]
                direct[y, z] += 1
                require((y - x) % (7 * p) == (z - x) % (7 * q) == 0)
                if dependent:
                    i = next(i for i, ui in enumerate(u) if ui)
                    r = v[i] * (y - x) - u[i] * (z - x)
                    require(r != 0 and distance(r) == 0)
                    count["proportional paths"] += 1
                else:
                    require(distance(p * dot(v, (7, 14)) - (z - x)) == 0)
                    count["independent paths"] += 1
            for y, z in direct:
                centers = []
                for x in set(f[a] for f in maps.values()):
                    if x in (y, z):
                        continue
                    left = [p for p in primes if (y - x) % p == 0]
                    right = [q for q in primes if (z - x) % q == 0]
                    require(max(len(left), len(right)) <= 1)
                    if not left or not right or left == right:
                        continue
                    first, second = maps[left[0]], maps[right[0]]
                    if first[a] == second[a] == x and first[b] == y and second[c] == z:
                        centers.append(x)
                require(all(distance(t - r) * j <= 6 * modulus
                            for r, t in combinations(centers, 2)))
                by_center[y, z] = len(centers)
                count["multiple centers"] += int(len(centers) >= 2)
                count["endpoint pairs"] += 1
            require(by_center == direct)
            count["position triples"] += 1
    require(min(count["multiple centers"], count["proportional paths"],
                count["independent paths"]) > 0)
    return dict(count)


if __name__ == "__main__":
    print("rotation comparisons", rotations())
    print("grid", grid())

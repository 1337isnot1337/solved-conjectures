"""Exact finite checks for the two written arguments. Run with assertions enabled."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod


def primes(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, p))]


def lift(residues):
    result, period = 0, 1
    for modulus, value in residues:
        result += (value - result) * pow(period, -1, modulus) % modulus * period
        period *= modulus
    return result


def construct(k):
    """Prescribe pair marks and solve simultaneously at all the small primes."""
    positions = range(k + 1)
    edges = list(combinations(positions, 2))
    marks = dict(zip(edges, primes(500)[4:]))
    assert len(marks) == len(edges)
    w = prod(marks.values())
    u = [prod(p for edge, p in marks.items() if i not in edge) for i in positions]
    c = 1 if k % 2 else 2
    residues = [[] for _ in positions]
    for p in (2, 3, 5, 7, *marks.values()):
        units = [1] * (k + 1)
        choices = [j for j in range(1, k + 1) if u[j] % p]
        j = choices[-1]
        target = c * u[0]
        modulus = p ** (1 + int(target % p == 0))
        rest = sum(u[i] for i in range(1, k + 1) if i != j)
        for v in range(1, modulus):
            if v % p and gcd(u[j] * v + rest, modulus) == modulus // p:
                units[j] = v
                break
        else:
            raise AssertionError((k, p, choices))
        for i in range(1, k + 1):
            residues[i].append((modulus, units[i]))
    m = [lift(row) for row in residues]
    m[0], remainder = divmod(sum(u[j] * m[j] for j in range(1, k + 1)), c * u[0])
    assert not remainder and m[0] > 0 and gcd(prod(m), 210 * w) == 1
    n = [w // u[i] * (prod(m) // m[i]) for i in positions]
    assert len(set(n)) == len(n)
    assert Q(c, n[0]) == sum(Q(1, x) for x in n[1:])
    for edge, p in marks.items():
        assert tuple(i for i, x in enumerate(n) if not x % p) == edge
    for root in positions:
        others = [i for i in positions if i != root]
        d = {j: marks[tuple(sorted((root, j)))] for j in others}
        e = {pair: p for pair, p in marks.items() if root not in pair}
        assert prod(e.values()) == u[root]
        assert n[root] == prod(d.values()) * prod(m[i] for i in others)
        b = {j: prod(p for pair, p in e.items() if j in pair) for j in others}
        for j in others:
            assert u[j] * d[j] * b[j] == prod(d.values()) * u[root]
        for (j, l), p in e.items():
            assert Q(u[j], u[l]) == Q(d[l] * (b[l] // p), d[j] * (b[j] // p))
            assert gcd(p, d[l] * (b[l] // p) * d[j] * (b[j] // p)) == 1
    return len(n), len(edges)


def rank(rows):
    matrix = [list(map(Q, row)) for row in rows]
    leading = 0
    for col in range(len(matrix[0])):
        pivot = next((i for i in range(leading, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[leading], matrix[pivot] = matrix[pivot], matrix[leading]
        x = matrix[leading][col]
        matrix[leading] = [a / x for a in matrix[leading]]
        for j in range(leading + 1, len(matrix)):
            y = matrix[j][col]
            matrix[j] = [a - y * b for a, b in zip(matrix[j], matrix[leading])]
        leading += 1
    return leading


def labels(k):
    # For a single prime check what the incident ratios determine,
    # including the case when the prime is absent from one assignment.
    vertices = range(k)
    edges = list(combinations(vertices, 2))
    rows = [[int(i in e) for e in edges] for i in vertices]
    assert rank(rows) == k
    diffs = [[a - b for a, b in zip(row, rows[0])] for row in rows[1:]]
    assert rank(diffs) == k - 1
    count = 0
    for choices in ([()] + edges, [(i,) for i in vertices]):
        for e, other in product(choices, repeat=2):
            delta = [int(j in e) - int(j in other) for j in vertices]
            assert (len(set(delta)) == 1) == (e == other)
            for j, l in combinations(vertices, 2):
                if delta[j] == delta[l] and j in e and l not in e:
                    assert j in other and l not in other
                count += 1
    for j, l in edges:
        signed = [a - b for a, b in zip(rows[j], rows[l])]
        assert signed[edges.index((j, l))] == 0
        assert signed.count(1) == signed.count(-1) == k - 2
    # log(3) > 1 by the first two positive terms for
    # log((1+x)/(1-x)) at x=1/2. Use an exact diagonal margin.
    gamma = Q(19 * (k + 1), 40)
    assert gamma * (1 + Q(1, 12)) > Q(k + 1, 2) > gamma
    return count


def sieve():
    count = 0
    for p in (3, 5, 7):
        for k in range(3, 7):
            # One binomial forces two units simultaneously. Its quotient
            # must remain a unit at the next digit.
            lifts = sum(
                1
                for a in range(p * p) if a % p
                for b in range(p * p) if b % p
                if (a + b) % p == 0 and (a + b) % (p * p)
            )
            assert lifts == p * (p - 1) ** 2
            assert Q(lifts, p**3) * Q(p - 1, p) ** (k - 2) == Q(p - 1, p) ** k
            # Different labels give rank two, even with one shared endpoint.
            for e in ((1, 2), (2, 3)):
                size = max(e) + 1
                freq = sum(
                    (a[0] + a[1]) % p == (a[e[0]] + 2 * a[e[1]]) % p == 0
                    for a in product(range(p), repeat=size)
                )
                assert freq == p ** (size - 2)
                count += 1
    return count


def finite_profiles():
    count = 0
    for n in (180, 720, 2520):
        for small in ({2}, {2, 5}, {2, 3, 7}, {2, 3, 5, 7, 11}):
            outside = [p for p in primes(n) if p > 7 and p not in small]
            z = [sum(not i % p for p in outside) for i in range(1, n + 1)]
            harmonic = sum(Q(1, p) for p in outside)
            assert Q(sum(t * t for t in z), n) <= harmonic + harmonic**2
            for a in range(1, n + 1):
                core = a
                for p in small:
                    while core % p == 0:
                        core //= p
                if core != 1:
                    continue
                values = [j for j in range(1, n // a + 1) if all(j % p for p in small)]
                left = sum(z[a * j - 1] > 0 for j in values)
                right = sum(n // (a * p) - sum(
                    any(j % q == 0 for q in small) for j in range(1, n // (a * p) + 1)
                ) for p in outside)
                assert left <= right == sum(z[a * j - 1] for j in values)
                count += 1
    for k in range(3, 15):
        for r in range(3, k + 1):
            # Every coordinate above this level would violate the edge row.
            assert r * (1 - Q(1, k)) >= r - 1
        for i in range(k * 10 - 9):
            x = Q(i, k * 10)
            assert x <= k * x * (1 - x)
    return count


if __name__ == "__main__":
    assert __debug__
    totals = [construct(k) for k in range(3, 10)]
    print(sum(n for n, _ in totals), "root projections and",
          sum(m for _, m in totals), "pair marks")
    print(sum(labels(k) for k in range(3, 11)), "ratio tests")
    print(sieve(), "local counts")
    print(finite_profiles(), "smooth-part counts and rounding tests")

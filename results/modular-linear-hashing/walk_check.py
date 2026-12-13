"""Finite checks of the rational-walk argument. All divisions are exact."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import gcd, prod


def labels(a, b, c):
    ratio = Fraction(c - a, b - a)
    return ratio.numerator, ratio.denominator


def verify_walks():
    # 7**8 is smaller than this modulus, so four-step endpoints lift uniquely.
    prime = 1_000_000_007
    assert 2 * 7**8 < prime
    points = range(8)
    nwalks = strict = 0
    for a in points:
        vertices = [x for x in points if x != a]
        lifted = {}
        for path in product(vertices, repeat=5):
            if any(x == y for x, y in zip(path, path[1:])):
                continue
            steps = [labels(a, x, y) for x, y in zip(path, path[1:])]
            nums = [abs(num) for num, den in steps]
            quotient = prod(Fraction(u, v) for u, v in steps)
            residue = (quotient.numerator * pow(quotient.denominator, -1, prime)) % prime
            assert lifted.setdefault(residue, quotient) == quotient
            assert quotient == Fraction(path[-1] - a, path[0] - a)
            residual = 1
            for i, (u, v) in enumerate(steps):
                past = gcd(v, prod(nums[:i]))
                future = gcd(v // past, prod(nums[i + 1:]))
                residual *= v // (past * future)
            assert quotient.denominator % residual == 0
            strict += residual != quotient.denominator
            nwalks += 1
    assert strict > 0
    return nwalks, strict


def verify_coefficients():
    # Fix the anchor and two points, then test the three possible denominators.
    trials = 0
    for a, b, c in permutations(range(-7, 8), 3):
        u, v = labels(a, b, c)
        second = labels(a, c, b)[1]
        third = labels(b, c, a)[1]
        assert second == abs(u) and third == abs(v - u)
        assert gcd(v, second) == gcd(v, third) == gcd(second, third) == 1
        trials += 1
    # Count the possibilities remaining after fixing three divisors two ways.
    counts = Counter()
    limit = 25
    factors = {v: [d for d in range(1, v + 1) if v % d == 0]
               for v in range(1, limit + 1)}
    for v in range(1, limit + 1):
        for u in range(-limit, limit + 1):
            if not u or not 0 < abs(v - u) <= limit or gcd(u, v) != 1:
                continue
            counts.update(product(factors[v], factors[abs(u)], factors[abs(v-u)]))
    for (d, e, f), count in counts.items():
        assert count * d * e * f <= limit * (e * f + 2 * limit)
        assert count * e * f <= 4 * limit**2
    return trials, len(counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to enable the assertions.")
    paths, strict = verify_walks()
    triples, classes = verify_coefficients()
    print(f"{paths} paths, {strict} strict divisibilities, {triples} triples, {classes} divisor classes")

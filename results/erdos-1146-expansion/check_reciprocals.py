"""Finite arithmetic checks for reciprocals.md. No third-party dependencies."""

from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, prod


def require(condition, tag):
    if not condition:
        raise ArithmeticError(tag)


def valuation(x, p):
    if x == 0:
        raise ValueError("zero")
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def inspect(b, c, a, m, j):
    tag = b, c, a, m, j
    primes = [p for p in range(2, max(b, c)+1)
              if b*c % p == 0 and all(p % d for d in range(2, p))]
    weights = {p: valuation(b, p) for p in primes}
    q = {p: valuation(c, p) for p in primes}
    degree = lcm(*(w for w in weights.values() if w))
    kappa = 4*b*c
    grid = [F(a*c**j, b**h) for h in range(1, m+1)]
    centers = {F(round(x)*b**h, c**j) for h, x in enumerate(grid, 1)
               if kappa * abs(x-round(x)) < 1}
    require(a not in centers, tag)
    intervals = []
    for xi in centers | {F(a)}:
        z = {p: max(-m*w, valuation(xi.denominator, p)-valuation(xi.numerator, p))
             if xi else -m*w for p, w in weights.items()}
        require(all(z[p] <= j*q[p] for p, w in weights.items() if not w), tag)
        left = max(F(z[p]-j*q[p], w) for p, w in weights.items() if w)
        # Store b^C and b^(degree R) so no floating point comparison is needed.
        arch = kappa*abs(a-xi) if xi != a else F(1, b*c**j)
        end = (arch*c**j)**(-degree)
        if F(b)**int(left*degree) < end:
            intervals.append((left, end, xi, z, arch))
    intervals.sort()
    require(intervals[-1][2] == a and intervals[-1][0] > -1, tag)
    checked = auxiliary = 0
    for size in range(2, len(intervals)+1):
        for run in combinations(intervals, size):
            left, end, centers, levels, arch = zip(*run)
            scale = prod(F(p)**max(z[p] for z in levels) for p in primes)
            scaled = [(x-centers[0])*scale for x in centers]
            require(all(x.denominator == 1 for x in scaled), tag)
            common = gcd(*map(int, scaled))
            vec = [int(x)//common for x in scaled]
            height = F(b)**int(left[-1]*degree)/end[0]
            require(max(map(abs, vec))**degree <= height, tag)
            pivot = arch.index(min(arch))
            actual = prod(abs(x-vec[pivot]) for i, x in enumerate(vec) if i != pivot)
            bound = prod(arch)/min(arch)
            for p in primes:
                exps = [z[p] for z in levels]
                pivot = exps.index(min(exps))
                actual *= F(p)**(-sum(valuation(abs(x-vec[pivot]), p)
                                      for i, x in enumerate(vec) if i != pivot))
                bound *= F(p)**(sum(exps)-min(exps))
            require(0 < actual <= bound, tag)
            gaps = [F(b)**int(u*degree)/v for u, v in zip(left[1:], end)]
            require(min(gaps) >= 1, tag)
            # Test both ways of charging the last interval in (5).
            penalty = F(1)
            for p, w in weights.items():
                slack = w*left[-1]+q[p]*j-levels[-1][p]
                other = w*(left[-1]-left[0]) if w else q[p]*j-levels[0][p]
                penalty *= F(p)**int(degree*min(slack, other))
            require(bound**degree*penalty <= prod(gaps), tag)
            checked += 1
            auxiliary += centers[-1] == a
    return checked, auxiliary


def run():
    total = auxiliary = shared = 0
    for b, c in ((2, 3), (3, 2), (6, 2), (10, 2), (12, 5), (12, 10), (30, 6)):
        m = 112
        a = sum(b**j for j in (0, 21, 45, 70, 91))
        for j in (0, 1, 4, 9, 17):
            choices = [a, a*b**20+1, 1]
            if gcd(b, c) == 1:
                choices.append((a*pow(c**j, -1, b**m)) % b**m)
            for x in set(choices):
                n, h = inspect(b, c, x, m, j)
                total += n
                auxiliary += h
                if gcd(b, c) > 1:
                    shared += n
    require(total > auxiliary > 0 and shared > 0, "coverage")
    print("interval lists", total, "with auxiliary endpoint", auxiliary,
          "with shared prime", shared)


if __name__ == "__main__":
    run()

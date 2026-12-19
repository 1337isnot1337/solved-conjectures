"""Exact finite consistency checks for slicing.md. Uses only Python 3."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt
from random import Random


def check(condition):
    if not condition:
        raise ArithmeticError("inconsistent calculation")


def energy(seq):
    return sum(t * t for t in Counter(x + y for x in seq for y in seq).values())


def local(p, weights):
    """Round the fourth roots UP, so the check is one-sided and exact."""
    total = sum(weights.values())
    folded = Counter()
    for a, w in weights.items():
        folded[a % p] += w
    if 4 * max(folded.values()) > 3 * total:
        return 0
    q = p * p
    check(2 * len(weights) <= q)
    scale = 1 << 28
    # For equal pair sums form the convolution of the rounded weights.
    rounded = {}
    for a, w in weights.items():
        z = w**3 * scale**4
        rounded[a] = 1 + isqrt(isqrt(z - 1))
        check((rounded[a] - 1)**4 < z <= rounded[a]**4)
    pairs = Counter()
    for a, x in rounded.items():
        for b, y in rounded.items():
            pairs[(a + b) % q] += x * y
    value = sum(n * n for n in pairs.values())
    check(20000 * value <= 19999 * total**3 * scale**4)
    return 1


def gap():
    count = 0
    # Repeated entries represent probabilities with a common denominator.
    for t in range(2, 9):
        for items in combinations_with_replacement(range(9), t):
            w = Counter(items)
            if len(w) <= 4:
                count += local(3, w)
    for signs in product((1, -1), repeat=12):
        count += local(5, {i * v % 25: 1 for i, v in enumerate(signs, 1)})
    rng = Random(1109)
    for p in (5, 7, 11):
        for _ in range(70):
            a = rng.sample(range(p*p), rng.randrange(2, p*p//2 + 1))
            count += local(p, {b: rng.randint(1, 40) for b in a})
    return count


def slices():
    # Enumerate cliques on [1,90] with all sums, including doubles, squarefree.
    sq = {i for i in range(1, 181)
          if all(i % (j*j) for j in range(2, isqrt(i) + 1))}
    pool = [i for i in range(1, 91) if 2*i in sq]

    def extend(u, rest):
        for j, a in enumerate(rest):
            v = u + (a,)
            if u:
                yield v
            yield from extend(v, [b for b in rest[j+1:] if a+b in sq])

    total = 0
    for v in extend((), pool):
        ev = energy(v)
        for p in (3, 5, 7):
            f = defaultdict(list)
            for a in v:
                f[a % (p*p)].append(a)
            check(not any(-a % (p*p) in f for a in f))
            e = {i: energy(w) for i, w in f.items()}
            ass = Counter()
            for a, b, c in product(v, repeat=3):
                d = a + b - c
                if d in v:
                    ass[tuple(x % (p*p) for x in (a, b, c, d))] += 1
            check(sum(ass.values()) == ev)
            for (a, b, c, d), x in ass.items():
                check((a+b-c-d) % (p*p) == 0)
                check(x**4 <= e[a]*e[b]*e[c]*e[d])
            total += 1
    return total


def clusters():
    # Use wider bins than the optimized asymptotic regime to get actual crowds.
    count = 0
    for X in (17, 23, 31, 37):
        ps = [i for i in range(3, X+1)
              if all(i % j for j in range(2, isqrt(i)+1))]
        for N in (X*X+1, 2*X*X+1):
            bins = defaultdict(list)
            for p in ps:
                for a in range(1, p*p):
                    bins[a*N//(p*p)].append((Fraction(a, p*p), a, p))
            for b in bins.values():
                check(len({p for _, _, p in b}) == len(b))
                if len(b) < 4:
                    continue
                check(len(b)**4 <= 256 * comb(len(b), 4))
                for z in combinations(sorted(b), 4):
                    def minor(i, j):
                        _, a, p = z[i]
                        _, c, r = z[j]
                        d = p*p*c-r*r*a
                        check(0 < N*d < X**4)
                        return d
                    a, b0, c, d, e, f = (minor(i, j)
                                         for i, j in combinations(range(4), 2))
                    check(b0*e == a*f+c*d)
                    p, q, r, s = (x[2] for x in z)
                    m = b0*c
                    x = Fraction(m*q*q, p*p)
                    y = Fraction(m*a*q*r*s, p**3)
                    check(y*y == x*(x-c*d)*(x-b0*e))
                    count += 1
    check(count > 0)
    return count


def exponents():
    for i in range(251):
        beta = Fraction(i, 1000)
        x = (4 + beta) / (15 + beta)
        y = 4*x-1
        check(x*2 < 1 and x/8 <= y <= x/2)
        check((1-x)*(3+beta) == 12*x-1)
        check(1-x == 11/(15+beta))
    return 251


if __name__ == "__main__":
    print("weighted local laws", gap())
    print("set and prime pairs", slices())
    print("crowded quadruples", clusters())
    print("exponent identities", exponents())

"""Integer and rational tests for CROSSING.md. Run with assertions enabled."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod


def product_cutoff(X, k):
    # Smallest positive integer with kth power strictly above X.
    z = 1
    while z**k <= X:
        z += 1
    return z


def first_overflow(primes, X):
    Q = 1
    for d, p in enumerate(primes):
        if Q*p > X:
            assert Q <= X < p**(d+1)
            return d
        Q *= p
    raise AssertionError("product did not cross")


def count_windows(records):
    pool = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    # Weights 1/p, so all the comparisons can be made as rational ones.
    total = sum(F(1, p*p) for p in pool)
    for X in (31, 35, 65, 91, 125, 385, 715, 1001):
        for length in (7, 13, 17):
            for r in range(3, 6):
                if pool[0]**r <= X:
                    continue
                B = length*((2*X).bit_length()-1)
                by_stop = Counter()
                by_start = Counter()
                for n in range(1, X+1):
                    hits = tuple(p for p in pool if (-n-1) % p < length)
                    assert all((p in hits) == any((n+j) % p == 0
                                                   for j in range(1, length+1))
                               for p in pool)
                    for choice in combinations(hits, r):
                        d = first_overflow(choice, X)
                        by_stop[d] += F(1, prod(choice))
                        by_start[choice[:d]] += F(1, prod(choice[d:]))
                        records["witnesses"] += 1
                    records["starts"] += 1
                for initial, value in by_start.items():
                    d = len(initial)
                    Q = prod(initial)
                    Z = product_cutoff(X, d+1)
                    assert Q <= X
                    cap = F(2*X*length**d, Q)*F(B, Z)**(r-d)/factorial(r-d)
                    assert 0 < value <= cap
                    records["starts with prescribed first set"] += 1
                for d, value in by_stop.items():
                    Z = product_cutoff(X, d+1)
                    cap = F(2*X*length**d, factorial(d))*total**d
                    cap *= F(B, Z)**(r-d)/factorial(r-d)
                    assert 0 < value <= cap
                    records["bounds by crossing index"] += 1


def exponents(records):
    for C in (F(201, 100), F(5, 2), F(3), F(4), F(8), F(101)):
        for beta in (F(0), F(1, 8), F(1, 2), (C-2)*F(9, 10)):
            a = C-1-beta
            if a <= 1:
                continue
            cutoff = (C-1)/(a-1)
            for extra in (F(1, 1000), F(1, 3), F(20)):
                s = cutoff+extra
                last = C-1-(a-1)*s
                assert last < 0
                prev = None
                for k in range(1, 51):
                    y = F(k, 50)
                    h = C-a*y+(s-y)*(1-a/y)
                    assert prev is None or prev < h
                    assert a*s/y**2-a-1 > 0
                    prev = h
                    records["exponent samples"] += 1
                assert h == last
                # Check the continuity step by rational halving.
                lam = F(1, 4)
                for _ in range(100):
                    sig = 1-(1+beta)/C-lam
                    y = (C+lam)/(C-lam)
                    u, v = (C-lam)*sig, (C+lam)*sig
                    if (0 < sig and y < s and v*s/y**2-u-1 > 0 and
                            C+lam-u*y+(s-y)*(1-v/y) < 0):
                        break
                    lam /= 2
                else:
                    raise AssertionError("parameter choice")
                records["perturbed thresholds"] += 1


def main():
    records = Counter()
    count_windows(records)
    exponents(records)
    print(dict(sorted(records.items())))


if __name__ == "__main__":
    main()

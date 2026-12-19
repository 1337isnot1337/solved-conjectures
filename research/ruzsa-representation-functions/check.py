"""Finite audits for the short-interval argument. Run with Python 3."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def plane(p):
    squares = {x * x % p for x in range(p)}
    w = next(w for w in range(1, p)
             if w not in squares and (1+w)*(3+w)*(1+3*w) % p)
    slopes = (1, w, 2*w*pow(1+w, -1, p) % p)

    def row(c):
        return {(x, (a*x*x+c) % p) for x in range(p) for a in slopes}

    # Vertical shifts translate the target. Include vertical and nonvertical lines.
    curve = row(0)
    for a, b in product(range(p), repeat=2):
        assert sum((x, (a*x+b) % p) in curve for x in range(p)) <= 6
    assert max(Counter(x for x, _ in curve).values()) <= 6
    targets = 0
    for k in (1, 2, 3, 5):
        expanded = set().union(*(row(c) for c in range(k)))
        counts = Counter(((x+s) % p, (y+t) % p)
                         for x, y in expanded for s, t in expanded)
        assert len(counts) == p*p
        assert 9 * min(counts.values()) >= k*k
        assert max(counts.values()) <= 18*k*k
        targets += p*p

    # One plane, cyclic correction and the integer endpoints of the lift.
    modulus = p*p
    residues = {(x+p*y-h) % modulus for x, y in expanded for h in (0, p)}
    cyclic = Counter((a+b) % modulus for a in residues for b in residues)
    extra_rows = 2
    stage = {j*modulus+a for j in range(1, extra_rows+2) for a in residues}
    integer = Counter(a+b for a in stage for b in stage)
    for n in range(3*modulus, (2*extra_rows+3)*modulus):
        assert integer[n] >= cyclic[n % modulus] >= counts[n % p, n//p % p]
    return targets, 2*extra_rows*modulus


def exponents():
    e = 12
    for start, end, bound in ((4, 7, 8), (7, 8, 7), (8, 9, 6),
                              (9, 11, 4), (11, 13, 2)):
        if start != 4:
            assert 4*start+3*bound >= 48
        e -= end-start
        assert e >= bound+1
    assert e == 3 and 3*(16+1) < 4*13


def witnesses():
    # A row can succeed at two targets, so individual events are dependent.
    values = ((), (0, 1), (0, 2), (1, 2))
    tests = ((1, 1), (1, 2), (2, 2), (1, 1, 1), (1, 2, 2))
    outcomes = list(product(values, repeat=5))
    for sizes in tests:
        possible = 0
        for outcome in outcomes:
            candidates = [list(combinations([q for q, v in enumerate(outcome)
                                             if i in v], size))
                          for i, size in enumerate(sizes)]
            if any(len(set().union(*sets)) == sum(sizes)
                   for sets in product(*candidates)):
                possible += 1
        # Exact union bound using the independence of disjoint rows.
        slots = list(range(len(sizes))) + [None]
        assignments = sum(all(row.count(i) == size for i, size in enumerate(sizes))
                          for row in product(slots, repeat=5))
        assert 0 < Fraction(possible, len(outcomes)) <= Fraction(assignments, 2**sum(sizes))
    # Reusing the same row can invalidate factorization.
    shared = ((), (0, 1))
    assert sum(0 in row and 1 in row for row in shared)/2 > (1/2)**2
    return len(outcomes), len(tests)


if __name__ == "__main__":
    exponents()
    totals = [plane(p) for p in (11, 13, 17, 19)]
    print("Plane targets and integer sums:", tuple(map(sum, zip(*totals))))
    print("Row outcomes and witness demands:", witnesses())

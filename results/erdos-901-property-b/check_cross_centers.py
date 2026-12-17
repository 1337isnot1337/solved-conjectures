"""Exact finite checks for the contact sampling and first-deletion arguments."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial


def require(condition):
    if not condition:
        raise ArithmeticError("cross-center check failed")


def draws(pool, steps, ell, probability=F(1), rows=()):
    if steps == 0:
        yield probability, rows
        return
    require(pool)
    total = sum(map(len, pool.values()))
    for A, options in pool.items():
        remainder = {B: edges for B, edges in pool.items() if not (A & B)}
        require(len(options) >= ell)
        mass = probability * F(len(options), total * comb(len(options), ell))
        for choice in combinations(options, ell):
            yield from draws(remainder, steps - 1, ell, mass, rows + ((A, choice),))


def sampling():
    labels = (3, 5, 10, 12, 48)  # Two-element sets as bit masks.
    # Each contact has at most four points in its list, some overlap other contacts.
    initial = {A: tuple((A, j) for j in range(3 + (A % 2))) for A in labels}
    deletions = [None] + [edge for options in initial.values() for edge in options]
    arrays = tests = 0
    for deleted in deletions:
        pool = {A: tuple(e for e in options if e != deleted) for A, options in initial.items()}
        h = min(map(len, pool.values()))
        first = sum(map(len, pool.values()))
        second = min(sum(len(v) for B, v in pool.items() if not A & B) for A in labels)
        upper = max(map(len, pool.values()))
        probabilities = Counter()
        mass = F(0)
        for probability, rows in draws(pool, 2, 2):
            mass += probability
            entries = tuple(e for _, chosen in rows for e in chosen)
            require(len(set(entries)) == 4 and deleted not in entries)
            require(not rows[0][0] & rows[1][0])
            for t in range(1, 5):
                for S in combinations(sorted(entries), t):
                    probabilities[S] += probability
            arrays += 1
        require(mass == 1)
        for S, probability in probabilities.items():
            r = len({A for A, _ in S})
            # One or two specified row positions. Use the actual two pool bounds.
            q1, q2 = F(upper, first), F(upper, second)
            bound = q1 + q2 if r == 1 else 2 * q1 * q2
            require(probability <= bound * F(2, h) ** len(S))
            tests += 1
    return arrays, tests


def patterns():
    # Five three-point edges. Count prescribed intersections, including repeated labels.
    edges = list(combinations(range(5), 3))[:5]
    tests = 0
    for a in (1, 2):
        for t in range(1, len(edges) + 1):
            counts = Counter()
            for S in combinations(edges, t):
                for witness in product(*(combinations(e, a) for e in S)):
                    counts[len(set(witness))] += 1
            for r in range(1, t + 1):
                require(counts[r] * factorial(r) <= comb(len(edges), t) * r**t * 3**(a*r))
                tests += 1
    return tests


def deletion():
    # Exhaust all orders and all realization sets, including the empty one.
    centers = range(5)
    tests = 0
    for size in range(6):
        for support in combinations(centers, size):
            for order in permutations(centers):
                for threshold in (1, 2, 3):
                    live = set(support)
                    charges = 0
                    for e in order:
                        if e in live:
                            live.remove(e)
                            charges += len(live) < threshold
                    require(charges == min(size, threshold))
                    tests += 1
    return tests


if __name__ == "__main__":
    outcomes, cases = sampling()
    print(f"{outcomes} ordered arrays and {cases} display probabilities")
    print(f"{patterns()} pattern bounds and {deletion()} first-deletion counts")

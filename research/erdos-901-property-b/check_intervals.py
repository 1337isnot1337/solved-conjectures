"""Exact small checks of the contact integral and the interval voting rule."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


def integral(i, j, lo, hi):
    """Integrate u^i (1-u)^j by expanding the second factor."""
    return sum(
        (-1) ** t * comb(j, t) * (hi ** (i + t + 1) - lo ** (i + t + 1))
        / (i + t + 1)
        for t in range(j + 1)
    )


def contact_checks():
    orders = 0
    for n in range(1, 8):
        for i in range(n):
            j = n - i - 1
            hits = 0
            for p in permutations(range(n)):
                orders += 1
                # Common point i is last in [0,i] and first in [i,n).
                hits += set(p[:i]) == set(range(i)) and p[i] == i
            assert hits == factorial(i) * factorial(j)
            assert Fraction(hits, factorial(n)) == integral(i, j, Fraction(0), Fraction(1))
            for q in (Fraction(1, 4), Fraction(2, 5), Fraction(2, 3)):
                cdf = sum(comb(n, k) * q**k * (1 - q) ** (n - k) for k in range(i + 1, n + 1))
                assert integral(i, j, Fraction(0), q) == Fraction(hits, factorial(n)) * cdf

    # Compute the same probability using memberships and then the order
    # inside the interval, or by integrating the common point's rank.
    windows = 0
    cuts = [Fraction(i, 8) for i in range(9)]
    for n in range(2, 8):
        for a, b in combinations(cuts, 2):
            w = b - a
            prob = sum(
                w ** (i + j + 1)
                * comb(n - 1, i) * a ** (n - i - 1)
                * comb(n - 1, j) * (1 - b) ** (n - j - 1)
                * Fraction(factorial(i) * factorial(j), factorial(i + j + 1))
                for i, j in product(range(n), repeat=2)
            )
            assert prob == integral(n - 1, n - 1, a, b)
            windows += 1
    return orders, windows


def families(points):
    rows = [frozenset(t) for r in range(1, len(points) + 1) for t in combinations(points, r)]
    return [list(f) for k in range(1, len(rows) + 1) for f in combinations(rows, k)]


def signable(points, minus, plus):
    for bits in product((0, 1), repeat=len(points)):
        positives = {v for v, bit in zip(points, bits) if bit}
        if all(e - positives for e in minus) and all(e & positives for e in plus):
            return True
    return False


def check_order(minus, plus, order, left, right, satisfiable, extra_blocks=frozenset()):
    """Check the right interval, with guards imposed before extracting a pair."""
    pos = {x: i for i, x in enumerate(order)}
    blocked = extra_blocks | {next(iter(e)) for e in minus if len(e) == 1}
    votes = {}
    replaced = False
    for row in plus:
        allowed = row - blocked
        if not allowed:
            return None
        x = min(allowed, key=pos.get)
        if x != min(row, key=pos.get):
            if pos[x] >= left:
                return None
            replaced = True
        votes[row] = x
    positives = set(votes.values())
    assert all(e & positives for e in plus)
    failures = [e for e in minus if e <= positives]
    if any(max(map(pos.get, e)) < left for e in failures):
        return None
    # At the outer end it is the original plus edge, with its minimum
    # in this interval, that cannot be entirely above the cutoff.
    if any(min(map(pos.get, e)) >= len(order) - right for e in plus):
        return None
    if not failures:
        assert satisfiable
    for e in failures:
        x = max(e, key=pos.get)
        assert left <= pos[x] < len(order) - right
        for f, chosen in votes.items():
            if x == chosen:
                assert e & f == {x}
                assert min(f, key=pos.get) == x
    return bool(failures), replaced


def voting_checks():
    points = tuple(range(3))
    # A late singleton vote can be the last point of a failed minus pair.
    # Checking only the minus rows in the outer guard would miss this.
    assert check_order([frozenset([1, 2])], [frozenset([1]), frozenset([2])],
                       points, 1, 1, False) is None
    fs = families(points)
    pairs = good = failures = replacements = unsat = 0
    for minus, plus in product(fs, repeat=2):
        if any(len(e & f) > 1 for e in minus for f in plus):
            continue
        pairs += 1
        sat = signable(points, minus, plus)
        for order in permutations(points):
            result = check_order(minus, plus, order, 1, 1, sat)
            if result is None:
                continue
            good += 1
            failures += result[0]
            replacements += result[1]
            unsat += not sat

    # Two disjoint minus pairs. The plus rows are all their transversals.
    # Add a plus row with a point blocked by a singleton from the ambient
    # instance outside this subsystem. This also tests nontrivial replacements.
    points = tuple(range(6))
    minus = [frozenset([0, 1]), frozenset([2, 3])]
    plus = [frozenset(t) for t in product(*minus)] + [frozenset([4, 5])]
    assert not signable(points, minus, plus)
    for order in permutations(points):
        result = check_order(minus, plus, order, 2, 1, False, frozenset([4]))
        if result is None:
            continue
        assert result[0]
        good += 1
        unsat += 1
        failures += 1
        replacements += result[1]
    assert unsat > 0 and replacements > 0
    return pairs, good, failures, replacements, unsat


if __name__ == "__main__":
    print("orders and windows", contact_checks())
    print("three-point pairs, guarded orders, failures, replacements, unsatisfiable",
          voting_checks())

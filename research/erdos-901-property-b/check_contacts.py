"""Small exhaustive checks for CONTACTS.md. Only standard-library code."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def subsets(s, smallest=0, largest=None):
    for k in range(smallest, min(len(s), largest or len(s)) + 1):
        yield from map(frozenset, combinations(s, k))


def restriction():
    # The states -1, 0 (free), +1 have equal probabilities.
    p = Fraction(1, 3)
    count = 0
    for u, v, a in product(range(1, 5), repeat=3):
        if a > min(u, v):
            continue
        n = u + v - a
        value = Fraction()
        for outcome in product((-1, 0, 1), repeat=n):
            outside = outcome[u - a :]
            if -1 not in outcome[:u] and 1 not in outside:
                value += Fraction(1, 2 ** outside.count(0))
        formula = (p / 2) ** a * ((1 + p) / 2) ** (u - a) / 2 ** (v - a)
        assert value / 3**n == formula
        count += 1
    print("opposite-contact identities", count)

    # Products of three outside weights on a common four-element set.
    count = 0
    rows = list(subsets(range(4)))
    for family in combinations(rows, 3):
        union = frozenset.union(*family)
        total = Fraction()
        for free in subsets(union):
            # On every other vertex of the union the sign must be -1.
            total += Fraction(1, 2 ** sum(len(free & row) for row in family))
        expected = total / 3 ** len(union)
        formula = prod(
            (1 - p) / 2 + p / 2 ** sum(x in row for row in family) for x in union
        )
        assert expected == formula <= Fraction(1, 2 ** len(union))
        count += 1
    print("outside triple products", count)


def packing():
    # Capacities and caps are measured in quarters.
    n = 4
    d = 2
    rows = list(subsets(range(n), 1, d))
    count = 0
    for contacts in combinations(rows, 4):
        for caps in product((1, 3, 5), repeat=len(contacts)):
            room = [4] * n
            weights = []
            for cap, contact in zip(caps, contacts):
                a = min(cap, *(room[v] for v in contact))
                weights.append(a)
                for v in contact:
                    room[v] -= a
            marks = {v for v in range(n) if room[v] == 0}
            assert 4 * len(marks) <= d * sum(weights)
            for v in range(n):
                assert (
                    sum(
                        c
                        for c, A in zip(caps, contacts)
                        if v in A and A.isdisjoint(marks)
                    )
                    <= 4
                )

            # Bernoulli probabilities a_j/(2d), with common denominator 8d.
            denom = 8 * d
            expectation = 0
            for selected in subsets(range(4)):
                prob = prod(
                    w if i in selected else denom - w for i, w in enumerate(weights)
                )
                isolated = sum(
                    all(i == j or contacts[i].isdisjoint(contacts[j]) for j in selected)
                    for i in selected
                )
                expectation += prob * isolated
            assert 16 * d * expectation >= sum(weights) * denom ** len(contacts)
            count += 1
    print("packing and isolation checks", count)


def conditioning():
    # Fix the center sign +1 by symmetry. A mask encodes 16 colorings.
    n = 4
    all_bits = (1 << (2**n)) - 1
    events = {}
    for row in subsets(range(n), 1):
        for sign in (-1, 1):
            events[row, sign] = sum(
                1 << i
                for i, colors in enumerate(product((-1, 1), repeat=n))
                if all(colors[v] == sign for v in row)
            )
    count = mixed = equal = 0
    for r in range(1, n + 1):
        center = frozenset(range(r))
        target = events[center, 1]
        for marks in subsets(center):
            eligible = [
                (mask, s == -1 and bool(A & marks) and bool(A & (center - marks)))
                for (A, s), mask in events.items()
                if (A, s) != (center, 1) and (s == 1 or not center & A or marks & A)
            ]
            for size in range(4):
                for group in combinations(eligible, size):
                    allowed = all_bits
                    for mask, _ in group:
                        allowed &= ~mask
                    if not allowed:
                        continue
                    left = (allowed & target).bit_count() * 2 ** len(center - marks)
                    assert left <= allowed.bit_count()
                    mixed += int(any(both for _, both in group))
                    equal += int(left == allowed.bit_count())
                    count += 1
    assert mixed and equal
    print("directed conditioning", count, "mixed contacts", mixed, "equalities", equal)


if __name__ == "__main__":
    restriction()
    packing()
    conditioning()

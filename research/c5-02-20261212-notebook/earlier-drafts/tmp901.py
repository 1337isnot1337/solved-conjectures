"""Finite diagnostics for CODEGREES.md. Only standard-library code."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def subsets(edge):
    for size in range(1, 4):
        yield from map(frozenset, combinations(edge, size))


def peel(family):
    # Use small nontrivial thresholds, decreasing in the prefix length.
    limit = {(1, 1): 8, (2, 1): 6, (2, 2): 5, (3, 1): 4, (3, 2): 3, (3, 3): 3}
    bad = defaultdict(set)
    live = list(family)
    while True:
        degree = defaultdict(int)
        for edge in live:
            for t in subsets(edge):
                degree[t] += 1

        def valid(order):
            return all(
                degree[t] >= limit[j, len(t)]
                for j in (1, 2, 3)
                for t in subsets(order[:j])
            )

        edge = next(
            (e for e in live if not any(valid(p) for p in permutations(e, 3))), None
        )
        if edge is None:
            break
        for t in subsets(edge):
            for j in range(len(t), 4):
                if degree[t] < limit[j, len(t)]:
                    bad[j, t].add(edge)
        live.remove(edge)
    for (j, t), edges in bad.items():
        assert len(edges) < limit[j, len(t)]
    return set(live), bad


def exposure():
    # A complete core with extra edges. Work in multiples of 1/16.
    family = list(map(frozenset, combinations(range(6), 4)))
    family.extend(map(frozenset, combinations(range(3, 8), 4)))
    family.extend(map(frozenset, [(0, 1, 6, 7), (0, 2, 5, 7)]))
    core, bad = peel(family)
    assert 0 < len(core) < len(family)
    histories = set()
    for cap, threshold in [(4, 6), (7, 2), (8, 0)]:
        charges = actual = 0
        current, final = defaultdict(int), defaultdict(int)
        for signs in product((-1, 1), repeat=8):
            order = []
            observed = set()
            selected = defaultdict(list)
            charged = []

            def weight(edge):
                fixed = edge & observed
                if not fixed:
                    return 2
                return 2 ** len(fixed) if len({signs[v] for v in fixed}) == 1 else 0

            while len(order) < cap:
                load = defaultdict(int)
                for edge in family:
                    if len(edge & observed) < 3:
                        for v in edge - observed:
                            load[v] += weight(edge)
                if max(load.values(), default=0) <= threshold:
                    break
                v = max(load, key=lambda x: (load[x], -x))
                charges += load[v]
                charged.extend(
                    e for e in family if v in e and len(e & observed) < 3
                )
                order.append(v)
                observed.add(v)
                for t in subsets(order):
                    if v not in t:
                        continue
                    indices = tuple(i for i, x in enumerate(order) if x in t)
                    for j in range(len(t), 4):
                        key = j, indices
                        for edge in bad.get((j, t), ()):
                            if len(edge & observed) == j:
                                selected[key].append(edge)
                                current[key] += weight(edge)

            histories.add(tuple(order))
            actual += 16 * sum(len({signs[x] for x in e}) == 1 for e in charged)
            for e in set(family) - core:
                if len(e & observed) >= 3:
                    assert any(e in batch for batch in selected.values())
            for key, batch in selected.items():
                final[key] += sum(map(weight, batch))
        assert charges == actual
        print(cap, sum(current.values()),sum(final.values()),[(k,current[k], final[k]) for k in current if current[k]!= final[k]][:5])
    assert len(histories) > 3
    print("exposure paths", len(histories), "core", len(core), "of", len(family))


def interval():
    # Compare the exact integral with a sum over positions of the pivot
    # among the ranks between the two cutoffs.
    cases = 0
    for a, b in product(range(1, 8), repeat=2):
        for p in [Fraction(1, 5), Fraction(1, 2), Fraction(3, 4)]:
            low = (1 - p) / 2
            high = 1 - low
            value = sum(
                (-1) ** j * comb(b - 1, j) * (high ** (a + j) - low ** (a + j))
                / (a + j)
                for j in range(b)
            )
            by_position = sum(
                comb(a - 1, i) * comb(b - 1, j)
                * low ** (a + b - 2 - i - j) * p ** (i + j + 1)
                / ((i + j + 1) * comb(i + j, i))
                for i in range(a) for j in range(b)
            )
            assert value == by_position <= 4*p*(1+p)**abs(a-b) / 2**(a+b)
            cases += 1
    print("pair integrals", cases)


if __name__ == "__main__":
    exposure()
    interval()


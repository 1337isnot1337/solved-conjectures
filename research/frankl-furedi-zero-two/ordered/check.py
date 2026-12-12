"""Finite cross-checks for PROOF.md. Standard library, no input files."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod


def check_intervals():
    checked = 0
    for t in range(1, 11):
        for rows in product(range(4), repeat=t - 1):
            # Each row is the values of B_j at the three relevant
            # positions after complementing, if needed, the middle to 0.
            triples = [(v // 2, 0, v % 2) for v in rows]
            passed = []
            for omitted in range(t + 1):
                keep = [j for j in range(t + 1) if j != omitted]
                passed.append(all(
                    row[keep[j] - j] != row[keep[j + 1] - j]
                    for j, row in enumerate(triples)
                ))
            string = [0] + [
                prod(row[0 if j < h else 2] for j, row in enumerate(triples))
                for h in range(t)
            ] + [0]
            assert passed == [a != b for a, b in zip(string, string[1:])]
            assert sum(passed) in {0, 2}
            checked += 1
    return checked


def keys(profile, p):
    """Global parameter triples making the parity and field tests pass."""
    used = [i for i, c in enumerate(profile) if c]
    for x, c in enumerate(profile):
        if c == 1:
            rest = [i for i in used if i != x]
            yield (
                (sum(profile) - len(used)) % 2,
                sum(rest) % p,
                (sum(i*i for i in rest)
                 + sum(i*(profile[i]-1) for i in used)) % p,
            )


def tables(bins):
    """Represent each XOR by its set of table indices, including vertices."""
    for j in range(max(map(len, bins)) - 1):
        pairs = [block[j:j+2] for block in bins if len(block) > j+1]
        # A vertex is (bin, position), so the tuple also specifies I.
        yield frozenset(product(*pairs))


def check_fields():
    checked = Counter()
    for p in (3, 5, 7):
        for r in range(2, 10):
            for parent in combinations_with_replacement(range(p), r + 1):
                vertices = [(i, j) for j, i in enumerate(parent)]
                groups = defaultdict(list)
                for removed in vertices:
                    bins = [[] for _ in range(p)]
                    for v in vertices:
                        if v != removed:
                            bins[v[0]].append(v)
                    profile = tuple(map(len, bins))
                    labels = list(keys(profile, p))
                    assert len(set(labels)) == len(labels) == profile.count(1)
                    tests = tuple(tables(bins))
                    assert len(tests) == max(profile) - 1 and all(tests)
                    for key in labels:
                        groups[key].append((removed, tests))
                for deletions in groups.values():
                    choices = [v for v, _ in deletions]
                    classes = {i for i, _ in choices}
                    # A common number of tests means all caps act identically.
                    assert len({len(tests) for _, tests in deletions}) == 1
                    if len(classes) == 2:
                        assert len(choices) == 2
                        assert all(parent.count(i) == 1 for i in classes)
                        assert deletions[0][1] == deletions[1][1]
                        checked["singleton pairs"] += 1
                        continue
                    assert len(classes) == 1
                    y, = classes
                    assert len(choices) == parent.count(y) >= 2
                    t = len(choices) - 1
                    for j, rows in enumerate(zip(*(tests for _, tests in deletions))):
                        if j >= t - 1:
                            assert len(set(rows)) == 1
                            continue
                        # For a fixed row its XOR, regrouped by the vertex
                        # chosen from y, must use the same outside terms for
                        # every input and every deletion.
                        outside = set()
                        for row, removed in zip(rows, choices):
                            keep = [v for v in choices if v != removed]
                            parts = defaultdict(set)
                            for index in row:
                                point, = [v for v in index if v[0] == y]
                                parts[point].add(tuple(v for v in index if v != point))
                            assert set(parts) == set(keep[j:j+2])
                            outside.update(map(frozenset, parts.values()))
                        assert len(outside) == 1
                    checked["nonsingleton groups"] += 1
                checked["parents"] += 1
    return dict(checked)


def check_means():
    cases = 0
    for p in (3, 5):
        for r in range(2, 10):
            exact = Counter()
            for labels in combinations_with_replacement(range(p), r):
                profile = tuple(labels.count(i) for i in range(p))
                assignments = factorial(r) // prod(map(factorial, profile))
                weight = Fraction(assignments, p**r)
                cap = max(profile)
                # Sum over parameter choices, each of probability 1/(2p^2),
                # and over the independent tables at their respective gaps.
                exact[cap] += weight * sum(1 for _ in keys(profile, p)) / (
                    2*p*p*2**(cap - 1)
                )
            for cap in range(1, r+1):
                lower = (
                    r - Fraction(r*(r-1), p) - Fraction(r*comb(r, cap+1), p**cap)
                ) / (p*p*2**cap)
                density = sum(exact[k] for k in range(1, cap+1))
                assert lower <= density <= Fraction(1, r)
                cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled")
    print("intervals", check_intervals())
    print("field and table checks", check_fields())
    print("exact mean comparisons", check_means())

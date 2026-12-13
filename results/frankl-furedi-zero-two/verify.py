"""Finite checks for the parity construction. Python 3.12+, standard library."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod


def facets(parent, p, k):
    """Group a parent's possible edges by the prescribed parity and field values.

    A column records which facets contain the corresponding random bit.
    Vertices are positions, so equal class labels still give distinct choices.
    """
    groups = defaultdict(lambda: defaultdict(int))
    for omitted in range(len(parent)):
        classes = defaultdict(list)
        for vertex, label in enumerate(parent):
            if vertex != omitted:
                classes[label].append(vertex)
        if max(map(len, classes.values())) > 2 * k:
            continue
        excess = tuple(max(0, len(classes.get(i, ())) - 1) for i in range(p))
        choices = [
            list(combinations(vertices, len(vertices) - 1))
            for vertices in classes.values()
        ]
        for x, vertices in classes.items():
            if len(vertices) != 1:
                continue
            a = sum(i for i in classes if i != x) % p
            b = (sum(i * i for i in classes if i != x)
                 + sum(i * count for i, count in enumerate(excess))) % p
            columns = groups[sum(excess) % 2, a, b]
            for parts in product(*choices):
                selection = tuple(sorted(v for part in parts for v in part))
                columns[excess, selection] ^= 1 << omitted
    return groups


def check_parents(p, k, max_r):
    parents = presets = outputs = maximum = 0
    for r in range(2, max_r + 1):
        for parent in combinations_with_replacement(range(p), r + 1):
            parents += 1
            for key, columns in facets(parent, p, k).items():
                presets += 1
                # All possible outputs under arbitrary choices of the bits.
                span = {0}
                for column in set(columns.values()):
                    span |= {word ^ column for word in span}
                outputs += len(span)
                for word in span:
                    weight = word.bit_count()
                    assert weight % 2 == 0 and weight <= 2 * k, (parent, key, word)
                    maximum = max(maximum, weight)
    assert maximum == 2 * k
    print(f"p={p}, k={k}, r=2..{max_r}: {parents} parents, {presets} active presets,"
          f" {outputs} outputs, maximum {maximum}")


def density(p, r):
    """Average over labeled r-sets via multinomial weights, then via a singleton."""
    total = 0
    for row in combinations_with_replacement(range(p), r):
        counts = Counter(row)
        if max(counts.values()) > 2:
            continue
        ways = factorial(r) // prod(factorial(v) for v in counts.values())
        total += ways * sum(v == 1 for v in counts.values())
    # Fix a singleton. The other p-1 classes are empty, single, or double.
    other = 0
    for doubles in range((r - 1) // 2 + 1):
        singles = r - 1 - 2 * doubles
        empty = p - 1 - singles - doubles
        if empty >= 0:
            other += (factorial(p - 1) * factorial(r - 1)
                      // (factorial(doubles) * factorial(singles) * factorial(empty) * 2**doubles))
    assert total == r * p * other
    return Fraction(total, 4 * p ** (r + 2))


if __name__ == "__main__":
    check_parents(5, 1, 8)
    check_parents(5, 2, 7)
    check_parents(3, 3, 8)
    for p in (3, 5, 7):
        print(f"p={p}, expected densities r=2..7:", *(density(p, r) for r in range(2, 8)))

"""Small exact checks for SPLIT.md, using the Python standard library."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


def force():
    count = 0
    for width in range(2, 6):
        slots = range(width)
        for length in range(width + 1):
            for vertices in combinations(slots, length):
                for targets in permutations(slots, length):
                    output = Counter()
                    for perm in permutations(slots):
                        new = list(perm)
                        for v, pos in zip(vertices, targets):
                            other = new.index(pos)
                            new[v], new[other] = new[other], new[v]
                        assert all(new[v] == p for v, p in zip(vertices, targets))
                        # Every true far edge keeps its assignment in this row.
                        for v, pos in enumerate(perm):
                            if v not in vertices and pos not in targets:
                                assert new[v] == pos
                        output[tuple(new)] += 1
                        count += 1
                    assert len(output) == factorial(width - length)
                    assert len(set(output.values())) == 1
    return count


def moments():
    checks = 0
    for width in range(2, 7):
        for size in range(1, width):
            for a, b in product(range(width + 1), repeat=2):
                counts = Counter()
                for x, y in product(range(size + 1), repeat=2):
                    ways = (comb(a, x) * comb(width-a, size-x)
                            * comb(b, y) * comb(width-b, size-y))
                    counts[x+y] += ways
                assert sum(counts.values()) == comb(width, size)**2
                for length in range(1, a+b+1):
                    value = sum(comb(z, length) * w for z, w in counts.items())
                    exact = Fraction(value, sum(counts.values()))
                    assert exact <= comb(a+b, length) * Fraction(size, width)**length
                    checks += 1
    return checks


def partitions(n, prefix=()):
    if len(prefix) == n:
        yield prefix
        return
    for label in range(max(prefix, default=-1) + 2):
        yield from partitions(n, prefix + (label,))


def colorings():
    # Two rows of four, split into two bins of width two. Up to
    # independent row permutations we can keep the bins fixed.
    rows = ((0, 1, 2, 3), (4, 5, 6, 7))
    bins = ((0, 1, 4, 5), (2, 3, 6, 7))
    count = 0
    for pieces in partitions(8):
        if any(max(Counter(pieces[v] for v in U).values()) > 2 for U in bins):
            continue
        colors = {}
        for j, U in enumerate(bins):
            for a, b in product(range(2), repeat=2):
                colors.update(zip(U, (2*j+a, 2*j+1-a, 2*j+b, 2*j+1-b)))
                if len({(pieces[v], colors[v]) for v in U}) == len(U):
                    break
            else:
                raise AssertionError(pieces)
        for row in rows:
            assert {colors[v] for v in row} == set(range(4))
        for v, w in combinations(range(8), 2):
            # Allow all exceptional edges across bins at once.
            if pieces[v] == pieces[w] or (v in bins[0]) != (w in bins[0]):
                assert colors[v] != colors[w]
        count += 1
    return count


if __name__ == "__main__":
    print("prescription-permutation pairs:", force())
    print("factorial moments:", moments())
    print("admissible piece partitions:", colorings())

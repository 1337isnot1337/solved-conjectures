"""Exact finite checks for DEFECTS.md. Run with Python 3, no dependencies."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


def negatives(edges, order):
    """Greedy rule, with a positive sign unless it completes an edge."""
    positive = set()
    for x in order:
        positive.add(x)
        if any(e <= positive for e in edges):
            positive.remove(x)
    return frozenset(order) - positive


def star(vertices):
    n = (len(vertices) + 1) // 2
    core = frozenset(vertices[: n - 1])
    petals = frozenset(vertices[n - 1 :])
    return [core | {x} for x in petals], petals


def untrimmed():
    # Core and petal labels can be permuted within their own classes.
    cases = 0
    previous = Fraction(0)
    for n in range(2, 10):
        vertices = range(2 * n - 1)
        edges, petals = star(vertices)
        missed = 0
        for positions in combinations(vertices, n - 1):
            core, outside = iter(range(n - 1)), iter(range(n - 1, 2 * n - 1))
            order = [next(core if i in positions else outside) for i in vertices]
            bad = negatives(edges, order)
            assert (petals <= bad) == (positions == tuple(range(n - 1)))
            missed += int(petals <= bad)
            cases += 1
        assert missed == 1
        scaled = Fraction(4**n * missed, comb(2 * n - 1, n))
        assert scaled > previous
        previous = scaled
    print(f"Single stars: {cases} interleavings for 2 <= n <= 9, one miss per n")


def two_stars():
    blocks = [range(5), range(5, 10)]
    (left, f), (right, g) = map(star, blocks)
    edges = left + right
    # Every pair of internal orders has the same number of interleavings.
    # Distinct blocks have disjoint constraints.
    counts = Counter()
    for x, y in product(*map(permutations, blocks)):
        bad = negatives(edges, x + y)
        assert bad == negatives(edges, tuple(z for pair in zip(x, y) for z in pair))
        counts[bad] += 1
    total = sum(counts.values())
    assert total == factorial(5) ** 2

    def hits(bad):
        return int(f <= bad) + int(g <= bad)

    frequencies = [
        Fraction(sum(c for bad, c in counts.items() if hits(bad) == h), total)
        for h in range(3)
    ]
    assert frequencies == [Fraction(i, 100) for i in (81, 18, 1)]
    cap = Fraction(49, 50)  # retained mass
    # A dual test assigns weight 1/2 to each distinguished triple.
    # In a capped law the cheapest retained mass fills smaller payoffs first.
    needed = cap
    cost = Fraction(0)
    for h, frequency in enumerate(frequencies):
        kept = min(frequency, needed)
        cost += kept * Fraction(h, 2)
        needed -= kept
    assert needed == 0
    lower = cost / cap
    assert lower == Fraction(17, 196)

    # Primal certificate. Density is relative to the original uniform law.
    keep = [Fraction(1), Fraction(17, 18), Fraction(0)]
    densities = {bad: keep[hits(bad)] / cap for bad in counts}
    assert all(0 <= d <= 1 / cap for d in densities.values())
    assert sum(counts[b] * d for b, d in densities.items()) == total
    good = [b for b, d in densities.items() if d >= Fraction(1, 2)]
    size = sum(counts[b] for b in good)
    assert Fraction(size, total) == Fraction(99, 100)

    values, rounded = {}, {}
    for triple in combinations(range(10), 3):
        test = frozenset(triple)
        values[test] = sum((c * densities[b] for b, c in counts.items() if test <= b), Fraction()) / total
        rounded[test] = Fraction(sum(counts[b] for b in good if test <= b), size)
        assert rounded[test] <= 2 * values[test] * Fraction(total, size)
    assert len(values) == 120
    assert max(values.values()) == values[f] == values[g] == lower
    assert max(rounded.values()) == rounded[f] == rounded[g] == Fraction(1, 11)
    print(f"Two stars: {total} pairs of orders, {len(values)} tests, optimum {lower}, "
          f"rounded mass {Fraction(size, total)}, rounded worst {max(rounded.values())}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled")
    untrimmed()
    two_stars()

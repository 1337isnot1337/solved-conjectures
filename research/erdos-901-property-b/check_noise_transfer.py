"""Finite checks for the two selection identities in NOISE-TRANSFER.md."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod


def cube_checks():
    # Each candidate event fixes its own nonzero signs. A rule may abstain.
    bits = list(product((-1, 1), repeat=2))
    cells = list(product((-1, 0, 1), repeat=2))

    def valid(d, x):
        return all(a == 0 or a == b for a, b in zip(d, x))

    actions = [[None] + [d for d in cells if valid(d, x)] for x in bits]
    mass = {d: Q(sum(valid(d, x) for x in bits), 4) for d in cells}
    kernel = {
        (d, e): prod(1 + Q(a * b, 4) for a, b in zip(d, e))
        for d, e in product(cells, repeat=2)
    }

    checked = 0
    for rule in product(*actions):
        counts = Counter(d for d in rule if d is not None)
        n = sum(counts.values())
        if not n:
            continue
        p = Q(n, 4)
        cost = sum(mass[d] for d in counts)
        mix = {d: Q(counts[d], n) for d in counts}
        accept = {d: Q(counts[d], 4) / mass[d] for d in counts}
        assert sum(mix[d] / accept[d] for d in counts) == cost / p

        # Direct noise enumeration from the forced subcube, independently
        # of the formula for the density in terms of the prescription.
        def density(y):
            return sum(
                mix[d] / mass[d]
                * prod(Q(3 if a == b else 1, 4) for a, b in zip(x, y))
                for d in counts
                for x in bits
                if valid(d, x)
            )

        u = [density(y) for y in bits]
        assert sum(u) == 4
        moment = sum(v * v for v in u) / 4
        assert moment == sum(
            mix[d] * mix[e] * kernel[d, e] for d, e in product(counts, repeat=2)
        )
        assert moment <= cost / p**2
        checked += 1
    assert checked == 624
    return checked


def fano_checks():
    edges = [frozenset((j + k) % 7 for k in (0, 1, 3)) for j in range(7)]
    assert len(set(edges)) == 7
    assert all(len(e & f) == 1 for e, f in permutations(edges, 2))
    counts = Counter()
    for order in permutations(range(7)):
        positive = set()
        for x in order:
            if not any(e <= positive | {x} for e in edges):
                positive.add(x)
        f = next(f for f in edges if f.isdisjoint(positive))
        first = min(f, key=order.index)
        earlier = positive.intersection(order[: order.index(first)])
        e = next(e for e in edges if first in e and e - {first} <= earlier)
        assert e & f == {first}
        assert max(e, key=order.index) == first
        counts[e, f] += 1

    # Compare the two forms of the four-label sum and check (7) in both
    # orientations. Use actual selection weights, with no pruning.
    n = sum(counts.values())
    assert n == 5040
    beta = Q(11, 10)
    assert Q(5, 4) ** 9 > beta**20
    sides = 0
    for rev in (False, True):
        pairs = list(product(edges, repeat=2))
        w = {
            (a, b): Q(49 * counts[(b, a) if rev else (a, b)], n)
            for a, b in pairs
        }
        assert sum(w.values()) == 49
        overlap = {(a, b): beta ** len(a & b) for a, b in pairs}
        avg = {(a, c): sum(w[a, b] * w[c, b] for b in edges) / 7 for a, c in pairs}
        left = sum((overlap[a, c] * avg[a, c]) ** 2 for a, c in pairs) / 49
        right = sum(
            w[a, b] * w[c, d] * overlap[a, c] ** 2 * w[a, d] * w[c, b]
            for a, b, c, d in product(edges, repeat=4)
        ) / 7**4
        assert left == right
        first = sum(
            w[a, b] * w[c, b] * overlap[a, c]
            for a, b, c in product(edges, repeat=3)
        ) / 7**3
        assert first**2 <= left
        sides += 1
    return n, len(counts), sides


if __name__ == "__main__":
    print("Nonempty two-bit selection rules:", cube_checks())
    print("Fano orders, selected labels and orientations:", fano_checks())

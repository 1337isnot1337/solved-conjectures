"""Finite checks on the counting and rounding arguments. Standard library only."""

from fractions import Fraction as F


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def families(n, r):
    """Subset operations for every set of r vertices of [n]."""
    return [mask for mask in range(1 << n) if mask.bit_count() == r]


def cover_masks(n):
    masks = range(1 << n)
    meet = [sum(1 << c for c in masks if c & edge) for edge in masks]
    size = [sum(1 << c for c in masks if c.bit_count() == j) for j in range(n + 1)]
    return meet, size, (1 << len(masks)) - 1


def triple_bound():
    n = 5
    pairs, triples = families(n, 2), families(n, 3)
    meet, size, all_masks = cover_masks(n)
    total = 0
    for edges in range(1 << len(pairs)):
        fixed = [pairs[i] for i in bits(edges)]
        large = [t for t in triples if all(t & e != e for e in fixed)]
        start = all_masks
        for e in fixed:
            start &= meet[e]
        p = next(j for j, s in enumerate(size) if s & start)
        for subset in range(1 << len(large)):
            covers = start
            for j in bits(subset):
                covers &= meet[large[j]]
            tau = next(j for j, s in enumerate(size) if s & covers)
            weight = sum(
                1 << (n - c.bit_count())
                for c in bits(covers)
                if all(not (covers >> (c ^ (1 << i))) & 1 for i in bits(c))
            )
            assert weight * 2 ** (tau - p) <= (2**n) * 3 ** (tau - p)
            total += 1
    print("Antichains of pairs and triples on five vertices", total)


def maximum_sets():
    n = 6
    pairs = families(n, 2)
    meet, size, all_masks = cover_masks(n)
    count = sharp = 0
    for graph in range(1 << len(pairs)):
        covers = all_masks
        for i in bits(graph):
            covers &= meet[pairs[i]]
        k = next(j for j, s in enumerate(size) if s & covers)
        number = (covers & size[k]).bit_count()
        t = graph.bit_count() - k
        lhs = number << (t + 1)
        rhs = (1 + (1 << t)) << k
        assert lhs <= rhs
        sharp += lhs == rhs
        count += 1
    print("Graphs on six vertices", count, "maximum-set equalities", sharp)


def ratios():
    q, t = F(1, 3), F(61, 50)
    assert 2 * q * t < 1 and 3 * q == 1 and t**3 > F(16, 9)
    assert q / t + 1 / t**2 < 1
    assert q + max(1 / t, q + F(4, 9)) < t and 2 * q * t**2 < 1
    # Three parts. At n/6^j = w, check the capacity at each upper end
    # and the slack at each lower end without numerical logarithms.
    for cost, extra in [(4, [-1, 0, 2]), (6, [-2, 0, 3])]:
        left = [1, F(3, 2), 3]
        upper = [F(3, 2), 3, 6]
        for w, v, m, e in zip(left, upper, [F(1, 2), 1, 2], extra):
            assert 3 * m >= v
            assert w**cost > F(6) ** e
    print("Strict four-part bound and three-part jump rounding passed.")


if __name__ == "__main__":
    triple_bound()
    maximum_sets()
    ratios()

"""Reconstruct common coefficients on two weighted binary examples, using exact arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

from check_dual_boxes import binary_bases, multiply_binomial, require, subsets


def extend(subspace, x):
    return subspace | frozenset(x ^ y for y in subspace)


def span(points):
    result = frozenset((0,))
    for x in points:
        result = extend(result, x)
    return result


LINE = frozenset((1, 2, 3))


def enumerate_branches(space):
    """At each node average over all choices of an exterior pivot class."""
    result = Counter()

    def expand(deleted, flats, mass):
        used = flats[-1]
        protected = used | extend(used, 1) | extend(used, 2) | extend(used, 3)
        outside = space - deleted - protected
        options = {extend(used, x) for x in outside}
        if not options:
            result[(deleted, flats)] += mass
            return
        for new in options:
            share = mass / len(options)
            expand(deleted, flats + (new,), share)
            more = deleted | (new - used) & outside
            if span(space - more) == span(space):
                expand(more, flats, share)

    expand(frozenset(), (frozenset((0,)),), Fraction(1))
    return result


def chain(branch):
    deleted, flats = branch
    return [(frozenset(sorted(deleted)[:i]), flats) for i in range(len(deleted) + 1)]


def count(n, j):
    return comb(n + j - 1, j)


def coefficients(space):
    active = enumerate_branches(space)
    output = []
    for key in sorted(active, key=lambda b: -len(b[0])):
        records = chain(key)
        k = len(records) - 1
        require(records[-1] == key and all(active[r] > 0 for r in records), "restoration")
        n = 1
        while any(active[r] * count(n, k) <= active[key] * count(n, j)
                  for j, r in enumerate(records[:-1])):
            n *= 2
        lam = active[key] / count(n, k)
        for j, r in enumerate(records):
            active[r] -= lam * count(n, j)
        output.append((records, lam, n))
    require(not any(active.values()) and sum(c for _, c, _ in output) == 1, "convexity")
    return output


def family(space, sizes, record):
    deleted, flats = record
    kept = space - deleted
    lengths = [len((b - a) & kept) for a, b in zip(flats, flats[1:])]
    require(all(lengths), "contracted factors")
    last = flats[-1]
    # Distinct nonzero cosets of this rank-two quotient are represented by 1,2,3.
    w, b, c = [sum(sizes[j] for j in kept if (i ^ j) in last) for i in (1, 2, 3)]
    require(w > 0 and b > 0 and c > 0, "line")
    return {u + (a, v) for u in product(*(range(x) for x in lengths))
            for a in range(b + c) for v in range(w + (c if a < b else 0))}


def direct(space, sizes, rank):
    # Test spanning by independent columns, using all individual copies.
    points = sorted(space)
    bases = binary_bases(points, rank)
    copies = [i for i, x in enumerate(points) for _ in range(sizes[x])]
    result = Counter()
    for take in subsets(range(len(copies))):
        support = {copies[i] for i in take}
        if any(b <= support for b in bases):
            multiply_binomial(result, len(copies) - len(take), len(take) - rank, 1)
    return result


def run(exterior, rank):
    space = LINE | frozenset(exterior)
    common = coefficients(space)
    for weights in ((1, 1, 1), (3, 1, 2), (1, 3, 2), (2, 1, 5)):
        sizes = {x: weights[x - 1] if x in LINE else 1 for x in space}
        top = sum(sizes.values()) - rank
        out = Counter()
        cache = {}
        for records, lam, n in common:
            previous = None
            for j, record in enumerate(records):
                if record not in cache:
                    ideal = family(space, sizes, record)
                    for v in ideal:
                        up = {v[:i] + (a + 1,) + v[i+1:] for i, a in enumerate(v)}
                        if not (up & ideal):
                            require(sum(v) == top - j, "purity", record, v)
                        for i, a in enumerate(v):
                            if a:
                                require(v[:i] + (a - 1,) + v[i+1:] in ideal, "order")
                    cache[record] = ideal
                ideal = cache[record]
                require(previous is None or ideal <= previous, "nesting", record)
                previous = ideal
                for vector in ideal:
                    out[j + sum(vector)] += lam * count(n, j)
        require(out == direct(space, sizes, rank), "full degree polynomial", weights)
    print("Dual rank:", rank, "positive terms:", len(common), "weight choices: 4")


if __name__ == "__main__":
    run((4, 5, 6, 7), 3)
    run((4, 8, 12, 13), 4)

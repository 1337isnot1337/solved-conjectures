"""Exact finite checks for the list coloring proof. No external dependencies."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import prod


def savings():
    # Q=3, three neighbors. Each has four equally likely outcomes,
    # no proposal or one of its three colors. Freeze outside proposals.
    q = 3
    base = set(range(q))
    lists = list(combinations(range(q+1), q))
    pairs = list(combinations(range(q), 2))
    cases = 0
    for assignment in product(lists, repeat=q):
        for bits in range(1 << len(pairs)):
            edges = {pair for k, pair in enumerate(pairs) if bits >> k & 1}
            for outside in (None, 0, 3):
                # A common exterior vertex can block any one of these colors.
                totals = Counter()
                for draw in product(*[(None,) + a for a in assignment]):
                    kept = [c for i, c in enumerate(draw)
                            if c is not None and c != outside and all(
                                i not in e or draw[sum(e)-i] != c for e in edges)]
                    saved = len(kept) - len(set(kept) & base)
                    credited = 0
                    for c in set(draw) - {None, outside}:
                        ix = tuple(i for i, v in enumerate(draw) if v == c)
                        if (len(ix) == 1 and c not in base) or (
                                len(ix) == 2 and c in base and ix not in edges):
                            credited += 1
                            totals[ix, c] += 1
                    assert saved >= credited
                    cases += 1

                # Count successful proposals a second way by fixing their
                # endpoints and excluding the color everywhere else.
                exact = Counter()
                for ix in [(i,) for i in range(q)] + pairs:
                    for c in range(q+1):
                        if (c == outside or ix in edges or
                                (c in base) != (len(ix) == 2) or
                                any(c not in assignment[i] for i in ix)):
                            continue
                        exact[ix, c] = prod(q+1-(c in a)
                                           for i, a in enumerate(assignment) if i not in ix)
                assert totals == exact
    print("First-trial proposal patterns:", cases)


def sizes(n, largest):
    if n == 0:
        yield ()
    for m in range(1, min(largest, n)+1):
        for tail in sizes(n-m, m):
            yield (m,) + tail


def injections():
    # All block size partitions up to Q=4. Each palette has either four
    # or five colors drawn from a common five-symbol universe.
    q = 4
    universe = set(range(q+1))
    least = Fraction(1)
    cases = 0
    for n in range(1, q+1):
        for shape in sizes(n, n):
            for omit in product(range(-1, q+1), repeat=len(shape)):
                # One representative up to renaming the missing colors.
                names = list(dict.fromkeys(v for v in omit if v >= 0))
                if names != list(range(len(names))):
                    continue
                palettes = [universe - {v} for v in omit]
                choices = [list(permutations(a, m)) for a, m in zip(palettes, shape)]
                total = 0
                for draw in product(*choices):
                    counts = Counter(c for block in draw for c in block)
                    total += sum(v == 1 for v in counts.values())
                    cases += 1
                observed = Fraction(total, prod(map(len, choices)))
                predicted = sum(Fraction(m, len(a)) * prod(
                    1-Fraction(k, len(b)) for j, (b, k) in enumerate(zip(palettes, shape))
                    if j != i and c in b)
                    for i, (a, m) in enumerate(zip(palettes, shape)) for c in a)
                assert observed == predicted
                least = min(least, observed/n)
    assert least >= Fraction(13, 100)
    print("Injection outcomes:", cases, "least singleton fraction in expectation:", least)


@cache
def worst(live, bounds):
    # Minimize over adaptive available lists. Every proposal hitting a
    # tracked color deletes it, even if that proposal will be discarded.
    if not bounds or not live:
        return Fraction(len(live))
    next_cost = [worst(live - {c}, bounds[1:]) for c in range(5)]
    return min(sum(next_cost[c] for c in avail) / k
               for k in range(bounds[0], 6) for avail in combinations(range(5), k))


def survival():
    cases = 0
    for m in range(1, 5):
        for bounds in product(range(1, 5), repeat=m):
            for k in range(1, 5):
                expectation = worst(frozenset(range(k)), bounds)
                factor = prod(1-Fraction(1, b) for b in bounds)
                assert expectation >= k * factor
                if k == 1:
                    assert expectation == factor
                cases += 1
    print("Adaptive survival minima:", cases)


if __name__ == "__main__":
    savings()
    injections()
    survival()

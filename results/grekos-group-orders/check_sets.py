"""Finite checks of the quotient obstruction and the coefficient estimate."""

from itertools import combinations_with_replacement, product
from math import comb


def quotient_example():
    digits = set(range(8)) | set(range(8, 64, 8))
    pairs = [[] for _ in range(64)]
    for a, b in combinations_with_replacement(sorted(digits), 2):
        pairs[(a + b) % 64].append((a, b))
    assert all(pairs)
    kept = {0, 1}
    assert pairs[18] == [(2, 16)] and kept.isdisjoint(pairs[18][0])
    reached = {0}
    steps = 0
    while len(reached) < 64:
        reached = {(x + b) % 64 for x in reached for b in kept}
        steps += 1
    k = len(digits - kept)
    upper = 4 * comb(k + 1, k)
    assert (k, upper, steps) == (13, 56, 63)
    print("quotient: deletions, upper bound upstairs, order downstairs", k, upper, steps)


def coefficient_cost(r, q, m):
    """Test all C in (Z/r)^q, up to translation, using exact powers.

    For each v minimize the weight of v-s with s in 2mC. Translating C
    permutes the targets, so a representative with zero in C suffices.
    """
    space = list(product(range(r), repeat=q))
    idx = {x: i for i, x in enumerate(space)}
    add = [[idx[tuple((a + b) % r for a, b in zip(x, y))] for y in space]
           for x in space]
    best = {}
    size = len(space)
    for mask in range(1, 1 << size, 2):
        points = [i for i in range(size) if mask & (1 << i)]
        reached = {0}
        for _ in range(2 * m):
            enlarged = {add[a][b] for a in reached for b in points}
            if len(enlarged) == len(reached):
                break
            reached = enlarged
        key = frozenset(reached)
        if key not in best:
            # Add one positive coordinate step at a time until all v occur.
            cost = 0
            while len(reached) != size:
                reached |= {add[a][r ** j] for a in reached for j in range(q)}
                cost += 1
            best[key] = cost
        assert r ** best[key] * len(points) ** (r - 1) <= size ** (r - 1)
    print("r, dimension, copies, subsets containing zero", r, q, 2 * m, 1 << (size - 1))


if __name__ == "__main__":
    quotient_example()
    for args in [(2, 3, 1), (3, 2, 1), (4, 2, 2), (6, 1, 1)]:
        coefficient_cost(*args)

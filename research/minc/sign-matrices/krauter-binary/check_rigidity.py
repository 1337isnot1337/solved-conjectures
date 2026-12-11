"""Small exact checks, independent of the proof by division and Gram matrices."""

from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod


def permanent(columns):
    return sum(prod(c[i] for i, c in enumerate(p)) for p in permutations(columns))


def verify_rectangular(m):
    # Flipping individual rows makes the first column positive. Column
    # permutation then leaves only multisets for the other positions.
    types = list(product((1, -1), repeat=m))
    perms = {
        c: permanent(tuple(types[j] for j in c))
        for c in combinations_with_replacement(range(len(types)), m)
    }
    selections = list(combinations(range(2 * m - 1), m))
    count = 0
    for c in combinations_with_replacement(range(len(types)), 2 * m - 2):
        ids = (0,) + c
        values = (perms[tuple(ids[i] for i in subset)] for subset in selections)
        first = next(values)
        equal = all(p == first for p in values)
        assert equal == (ids[-1] == 0)
        count += 1
    return count


def verify_cover(n, negatives, bound):
    rows = [(2 * j, set()) for j in range(1, n // 2 + 1)]
    rows.extend((1, b) for b in negatives)
    assert len(rows) == n
    matrix = [tuple(-1 if i in b else 1 for i in range(1, n + 1)) for _, b in rows]
    for x in product((0, 1), repeat=n):
        f = prod(h - sum(a * v for a, v in zip(row, x))
                 for (h, _), row in zip(rows, matrix))
        assert f == (0 if any(x) else bound)
    assert permanent(tuple(zip(*matrix))) == bound


if __name__ == "__main__":
    print("Normalized column multisets:", [verify_rectangular(m) for m in range(1, 5)])
    example = ((1, 1, 1),) * 2 + ((-1, -1, 1),) * 2
    assert {permanent(c) for c in combinations(example, 3)} == {-2}
    verify_cover(1, [set()], 1)
    verify_cover(3, [set(), {1}], 2)
    verify_cover(5, [{1, 2}, {3, 4}, {1, 3}], 8)
    print("Four-column exception and one-vertex formulas at 1, 3, 5 passed.")

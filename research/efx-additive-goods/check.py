"""Small exact checks for the EFX completion note. No solver or numerical tolerances."""

from itertools import combinations, permutations, product
from math import prod


def determinant(matrix):
    n = len(matrix)
    return sum(
        (-1) ** sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        * prod(matrix[i][p[i]] for i in range(n))
        for p in permutations(range(n))
    )


def check_completion(name, rows, ordered=False):
    n, m = len(rows), len(rows[0])
    values = [
        [sum(row[j] for j in range(m) if mask >> j & 1) for mask in range(1 << m)]
        for row in rows
    ]
    if ordered:
        assert determinant(rows)
        for j in range(m):
            assert rows[j][j] == min(rows[j])
        for first, last in combinations(range(1 << m), 2):
            gaps = [v[first] - v[last] for v in values]
            assert all(gaps)
            assert sum(a * b < 0 for a, b in zip(gaps, gaps[1:])) <= 1

    # For each observer cache the highest value after a single deletion.
    trimmed = [
        [max((v[s ^ (1 << j)] for j in range(m) if s >> j & 1), default=0)
         for s in range(1 << m)]
        for v in values
    ]
    full, partial = set(), set()
    for owners in product(range(n + 1), repeat=m):
        bundles = [0] * (n + 1)
        for j, owner in enumerate(owners):
            bundles[owner] |= 1 << j
        u = tuple(v[bundles[i]] for i, v in enumerate(values))
        if all(u[i] >= row[s] for i, row in enumerate(trimmed) for s in bundles[:n]):
            (partial if bundles[n] else full).add(u)
    assert full and partial
    for u in partial:
        assert any(all(a <= b for a, b in zip(u, w)) for w in full), u
    print(name, len(partial), "partial utility profiles covered by", len(full), "complete")


def check_exchange():
    # Four agents, two copies of each old bundle. Both roots are exactly 1/2.
    # L discards (16,4), R discards (4,16), and each core has two goods.
    g = (10, 10)
    left, right = [(8, 12)] * 2, [(12, 8)] * 2
    dl, dr = (16, 4), (4, 16)
    old = [left + [dl]] * 2 + [right + [dr]] * 2
    for t in range(4):
        def value(bundle):
            return sum((3 - t) * a + t * b for a, b in bundle)

        floor = value(old[t])
        assert floor == max(map(value, old))
        for j, bundle in enumerate((left + [g], right + [g], right + [dl], left + [dr])):
            assert all(value(bundle[:k] + bundle[k + 1:]) <= floor for k in range(3))
            if t in (0, 3):
                assert (value(bundle) > floor) == (j in ((1, 2) if t == 0 else (0, 3)))
    print("coincident roots and disjoint exchanges checked")


if __name__ == "__main__":
    check_exchange()
    check_completion("two rays", [[(3 - i) * a + i * b for a, b in
                     ((0, 1), (0, 3), (1, 0), (2, 0), (4, 0), (0, 0))]
                     for i in range(4)] + [[0] * 6])
    check_completion("lower boundary", [[(3 - i) * a + i * b for a, b in
                     ((1, 12), (2, 6), (3, 4), (4, 3), (6, 2), (12, 1))]
                     for i in range(4)])
    xs = [1, 3, 10, 31]
    scale = prod(xs)
    check_completion("full rank", [[2 * (x * scale + s * s * (scale // x)) + (s == x)
                     for x in xs] for s in xs], ordered=True)

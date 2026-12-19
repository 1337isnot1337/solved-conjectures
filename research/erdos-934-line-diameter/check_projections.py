"""Local finite checks for the affine projection obstruction. Python >= 3.10."""
from itertools import combinations, permutations, product


def blocks(q):
    # The support condition only refers to positions, not edge multiplicities.
    grid = list(product(range(q), repeat=2))
    count = 0
    for mask in range(1 << len(grid)):
        rows, cols = set(), set()
        points = [p for i, p in enumerate(grid) if mask >> i & 1]
        for x, y in points:
            rows.add(x)
            cols.add(y)
        if all(x == u or y == v for (x, y), (u, v) in combinations(points, 2)):
            assert min(len(rows), len(cols)) <= 1
            count += 1
    return count


def two_directions(q):
    # The match between parallel lines in any affine plane is a permutation.
    # Label the first row in order. Enumerate all possible labelings of the
    # second row and all compatible matchings, ignoring the remaining geometry.
    matches = list(permutations(range(q)))
    for labels in matches:
        valid = [m for m in matches if all(labels[m[x]] == x for x in range(q))]
        assert len(valid) == 1
    return len(matches) ** 2


def selected():
    # At order two, allow a point class to contain vertices with different
    # labels. Vary all splits of its four vertices among two labels and unused.
    choices = [(i, j) for i in range(5) for j in range(5 - i)]
    cells = list(product(range(2), repeat=2))
    best = 0
    for masses in product(choices, repeat=4):
        left, right = map(sum, zip(*masses))
        if left != right or left <= best:
            continue
        if any((x == u or y == v) and (a * d or b * c)
               for ((x, y), (a, b)), ((u, v), (c, d))
               in combinations(zip(cells, masses), 2)):
            continue
        best = left
    assert best == 4
    return best


if __name__ == "__main__":
    assert __debug__, "assertions required"
    print("compatible supports", [(q, blocks(q)) for q in (2, 3, 4)])
    print("labeling and matching pairs", [(q, two_directions(q)) for q in range(2, 7)])
    print("largest equal label mass, point capacity four", selected())
    orders = [q for q in range(15, 40) if (q - 15 + 2)**2 < q]
    assert orders == [15, 16, 17]
    print("excluded projection orders in [15, 39]", orders)

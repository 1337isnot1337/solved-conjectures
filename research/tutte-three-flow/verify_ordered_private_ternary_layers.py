"""Check all two-by-two private-part grids with two red and two blue labels."""

from itertools import combinations, product

from verify_four_layer_ternary_cuts import rank_and_determinant


EDGES = list(product(range(2), range(2), range(2), range(2)))
ALL = (1 << len(EDGES)) - 1
SIGNS = list(product((-1, 1), repeat=8))
ORDERS = ((0, 0), (0, 1), (1, 0))


def compare(a, b):
    return (a > b) - (a < b)


def physical_row(terms):
    row = [0] * 8
    for col, val in terms:
        row[col] = val
    return tuple(row)


def ordinary_row(edge):
    a, b, blue, label = edge
    return physical_row(((a, 1), (2 + b, -1 if blue else 1), (4 + 2 * blue + label, -1)))


def passing(row):
    return sum(1 << j for j, signs in enumerate(SIGNS)
               if sum(x * y for x, y in zip(row, signs)) % 3)


def compatible_masks(p, q):
    clashes = []
    for i, j, blue, label in EDGES:
        bad = 0
        for pos, (a, b, other_blue, other_label) in enumerate(EDGES):
            if (blue, label) != (other_blue, other_label):
                continue
            if compare(p[i], p[a]) != (1 if blue else -1) * compare(q[j], q[b]):
                bad |= 1 << pos
        clashes.append(bad)
    result = bytearray(1 << len(EDGES))
    result[0] = 1
    for mask in range(1, len(result)):
        bit = mask & -mask
        rest = mask ^ bit
        result[mask] = result[rest] and not rest & clashes[bit.bit_length() - 1]
    return [mask for mask, good in enumerate(result) if good]


def ordinary_auxiliary_trees(indices):
    if len(indices) <= 1:
        return [()]
    trees = []
    for links in combinations(combinations(indices, 2), len(indices) - 1):
        seen = {indices[0]}
        for _ in indices:
            for i, j in links:
                if i in seen or j in seen:
                    seen.update((i, j))
        if len(seen) == len(indices):
            trees.append(links)
    return trees


def check_packing(mask):
    present = [i for i in range(len(EDGES)) if mask & (1 << i)]
    groups = [[i for i in present if EDGES[i][2:] == color] for color in product(range(2), repeat=2)]
    sizes = [len({EDGES[i][a] for i in present}) for a in (0, 1)]
    for family in product(*(ordinary_auxiliary_trees(g) for g in groups)):
        links = [link for tree in family for link in tree]
        choices = []
        for a in (0, 1):
            choices.append([None] if sizes[a] == 1 else
                           [link for link in links if EDGES[link[0]][a] != EDGES[link[1]][a]])
        assert any(x is None or x != y for x, y in product(*choices))


def check():
    ordinary = [ordinary_row(edge) for edge in EDGES]
    passing_rows = list(map(passing, ordinary))
    ordered_subsets = [(p, q, compatible_masks(p, q)) for p, q in product(ORDERS, repeat=2)]
    total = failures = cores = nonsquare_cores = 0
    h = physical_row(((2, 1), (4, 1), (6, -1)))
    for red_k, blue_k in product(range(2), repeat=2):
        k = physical_row(((0, 1), (4 + red_k, 1), (6 + blue_k, 1)))
        assignments = [passing(h) & passing(k)] + [0] * ALL
        for mask in range(1, ALL + 1):
            bit = mask & -mask
            assignments[mask] = assignments[mask ^ bit] & passing_rows[bit.bit_length() - 1]
            if assignments[mask]:
                continue
            exposed = [i for i in range(len(EDGES)) if mask & (1 << i)]
            if all(assignments[mask ^ (1 << i)] for i in exposed):
                rows = [h, k] + [ordinary[i] for i in exposed]
                used = [j for j in range(8) if any(row[j] for row in rows)]
                ordinary_used = [[ordinary[i][j] for j in used] for i in exposed]
                assert rank_and_determinant(ordinary_used)[0] == len(used) - 2
                check_packing(mask)
                cores += 1
                nonsquare_cores += len(rows) != len(used)
        for p, q, masks in ordered_subsets:
            root_cell = sum(1 << i for i, (a, b, _, _) in enumerate(EDGES)
                            if p[a] == p[0] and q[b] == q[0])
            for mask in masks:
                total += 1
                fails = not assignments[mask]
                failures += fails
                assert fails == (not assignments[mask & root_cell])
                if fails:
                    for blue, label in ((0, 0), (0, red_k), (1, 0), (1, blue_k)):
                        assert any(mask & root_cell & (1 << i) and row[2:] == (blue, label)
                                   for i, row in enumerate(EDGES))
                if p[0] != p[1] and q[0] != q[1]:
                    four_edges = (not red_k and not blue_k and mask & 1 and
                                  mask & (1 << EDGES.index((0, 0, 1, 0))))
                    assert fails == bool(four_edges)
    print(f"{4 * (ALL + 1):,} distinct marked systems")
    print(f"{total:,} ordered systems, including {failures:,} failures")
    print(f"{cores} row-minimal systems, including {nonsquare_cores} nonsquare systems")


if __name__ == "__main__":
    check()

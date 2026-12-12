"""Cross-check the pair table and three-cycle assembly in THREE-INTERSECTIONS.md."""

from itertools import product


def pair_types(p):
    """Walk all simple cycles of each weighted two-cycle union, retaining v.

    Four branch sites are v=0, u=1 and the two ends 2,3 of the second
    intersection. Parallel arms are separate paths with private interiors.
    The position bound puts the entry distances in p + {0,...,4}.
    """
    for h, a, b, reverse in product(range(1, 4), range(5), range(5), range(2)):
        edges = [(0, 1, 1), (2, 3, h)]
        for x, end in ((a, 2), (b, 2 + reverse)):
            edges.append((1, end, p + x - 1))
            edges.append((0, 5 - end, p + 3 - x - h))
        cycles = {}

        def visit(start, here, vertices, used, length):
            for i, (x, y, cost) in enumerate(edges):
                if i in used or here not in (x, y):
                    continue
                nxt = x + y - here
                if nxt == start:
                    cycles[used | {i}] = (length + cost, 0 in vertices)
                elif nxt not in vertices:
                    visit(start, nxt, vertices | {nxt}, used | {i}, length + cost)

        for v in range(4):
            visit(v, v, {v}, frozenset(), 0)
        if any(n < 2 * p or n in (2 * p + 2, 4 * p + 4) for n, _ in cycles.values()):
            continue
        if sum(n == 2 * p + 3 and at_v for n, at_v in cycles.values()) == 2:
            yield h, a, b, reverse


def count_stars(types):
    # Pair i is used by cycles i-1 and i. A bit says whether the two
    # halves of that cycle run to the correspondingly labeled arms.
    for rows in product(types, repeat=3):
        for same in product(range(2), repeat=3):
            if any(row[3] != same[i - 1] ^ same[i] for i, row in enumerate(rows)):
                continue
            for i in range(3):
                h, _, b, _ = rows[i - 1]
                k, a, _, _ = rows[i]
                if b + a + (h + k) * same[i - 1] != 3:
                    break
            else:
                yield rows, same


def count_common_paths(types):
    # The maximal path common to all three second intersections can
    # extend in one pair at each end. Enumerate both extensions.
    for k, left, right, x, y in product(range(1, 3), range(3), range(3), range(1, 3), range(1, 3)):
        extra = [(x * (i == left), y * (i == right)) for i in range(3)]
        choices = [[t for t in types if t[0] == k + sum(e)] for e in extra]
        for rows in product(*choices):
            for side in product(range(2), repeat=3):
                if any(row[3] != (side[i - 1] == side[i]) for i, row in enumerate(rows)):
                    continue
                for i in range(3):
                    s = side[i - 1]
                    distance = rows[i - 1][2] + extra[i - 1][s] + k
                    distance += rows[i][1] + extra[i][1 - s]
                    if distance != 3:
                        break
                else:
                    yield rows, extra, side


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    table = {(1, 0, 3, 0), (2, 0, 2, 0), (1, 1, 3, 1),
             (2, 0, 0, 1), (2, 2, 2, 1), (3, 1, 1, 1)}
    for p in (7, 15, 31, 63):
        types = set(pair_types(p))
        assert types == table | {(h, b, a, r) for h, a, b, r in table}
        print(f"P={2*p+2} verified {len(types)} ordered pair types")
    assert not list(count_common_paths(types))
    stars = list(count_stars(types))
    assert len(stars) == 2
    for rows, same in stars:
        assert not any(same)
        assert all(h == 1 and {a, b} == {0, 3} and r == 0 for h, a, b, r in rows)
    print("No shared path, two orientations of the three short paths.")

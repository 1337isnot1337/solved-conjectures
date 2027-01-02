"""Verify the physical cut projection and the obstruction to divided-rank rounding."""

from itertools import combinations


def subsets(mask):
    current = mask
    while True:
        yield current
        if current == 0:
            break
        current = (current - 1) & mask


def check_petersen():
    vertices = list(combinations(range(5), 2))
    edges = [(i, j) for i, v in enumerate(vertices) for j, w in enumerate(vertices[:i])
             if set(v).isdisjoint(w)]
    n = len(vertices)
    pool = sum(1 << i for i, v in enumerate(vertices) if 0 not in v)
    full = (1 << n) - 1
    edge_masks = [(1 << i) | (1 << j) for i, j in edges]
    widths = [sum((s & e).bit_count() == 1 for e in edge_masks) for s in range(full + 1)]
    signs = [2 * (s & pool).bit_count() - s.bit_count() for s in range(full + 1)]
    g = [(5 * value + 3 * width) // 2 for value, width in zip(signs, widths)]
    assert widths[pool] == max(widths) == 12
    assert all((v + width) % 5 == 0 for v, width in zip(g, widths))
    ranks = {}
    for x in subsets(pool):
        costs = [g[s] + 5 * (x & ~s).bit_count() for s in range(full + 1)]
        ranks[x] = min(costs)
        minimizers = [s for s, value in enumerate(costs) if value == ranks[x]]
        assert all(widths[s] <= 7 for s in minimizers)
        for s in minimizers:
            for bank in (s, full ^ s):
                rest = bank
                while rest:
                    component = rest & -rest
                    while True:
                        grown = component
                        for e in edge_masks:
                            if component & e:
                                grown |= e & bank
                        if grown == component:
                            break
                        component = grown
                    assert component & pool
                    rest ^= component
        integral = all(5 * (x & s).bit_count() <= g[s] for s in range(full + 1))
        assert integral == (ranks[x] == 5 * x.bit_count())
    assert ranks[0] == 0 and ranks[pool] == 5
    assert all(ranks[s] == 5 for s in subsets(pool) if s.bit_count() == 1)
    for x in subsets(pool):
        for y in subsets(pool):
            assert ranks[x] + ranks[y] >= ranks[x & y] + ranks[x | y]
    return len(ranks)


def check_coverage(sets, feasible_pair):
    ground = (1 << len(sets)) - 1
    m = {x: min(10, len(set().union(*(s for j, s in enumerate(sets) if x >> j & 1))))
         for x in subsets(ground)}
    rank = {x: value // 5 for x, value in m.items()}
    assert m[0] == 0 and m[ground] == 10
    assert all(m[x] + m[y] >= m[x | y] + m[x & y] for x in m for y in m)
    assert any(rank[x] + rank[y] < rank[x | y] + rank[x & y] for x in m for y in m)
    assert any(x.bit_count() == 2 and m[x] == 10 for x in m) == feasible_pair


if __name__ == "__main__":
    checked = check_petersen()
    check_coverage([{0, 1, 2, 3, 4}, {0, 1, 5, 6, 7}, {5, 6, 8, 9, 10}], True)
    check_coverage([{0, 1, 2, 3, 4}, {0, 5, 6, 7, 8}, {0, 9, 10, 11, 12}], False)
    print(f"{checked} physical projected ranks and both abstract rounding outcomes verified")

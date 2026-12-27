"""Finite cross-checks for the ordered cycles construction.

Run with Python 3.11 or later and assertions enabled. This checks examples
of the upper bound. The general proof and lower bounds are written.
"""
from itertools import combinations, combinations_with_replacement


def lists(total):
    if not total:
        yield ()
    for size in (2, 3):
        if size <= total:
            for suffix in lists(total - size):
                yield (size,) + suffix


def vertices(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask ^= first


def join(graph, u, v):
    assert u != v
    graph[u] |= 1 << v
    graph[v] |= 1 << u


def clique(graph, pool, size):
    """Exact decision by branching on the first vertex of the clique."""
    if not size:
        return True
    for u in vertices(pool):
        if pool.bit_count() < size:
            return False
        pool ^= 1 << u
        if clique(graph, pool & graph[u], size - 1):
            return True
    return False


def core(parts):
    """Construct the actual graph by complementing the cycle construction."""
    n = 3 * sum(parts)
    whole = (1 << n) - 1
    conflicts = [0] * n
    start = 0
    for size in parts:
        end = start + 3 * size
        for u in range(start, end):
            join(conflicts, u, start if u + 1 == end else u + 1)
        for u in range(0, start, 3):
            for v in range(start + 1, end, 3):
                join(conflicts, u, v)
        start = end
    graph = [whole & ~((1 << v) | row) for v, row in enumerate(conflicts)]
    neighborhoods = [
        sum(1 << u for u in range(n) if u % 3 != omitted) for omitted in range(3)
    ]
    return graph, neighborhoods


def pre_core(parts):
    ell = sum(parts)
    g, sets = core(parts)
    assert not clique(g, (1 << len(g)) - 1, ell + 2)
    for h in sets:
        assert h.bit_count() == 2 * ell
        assert not clique(g, h, ell + 1)
        for v in range(len(g)):
            if not h & (1 << v):
                assert clique(g, h & g[v], ell)
    for h, j in combinations_with_replacement(sets, 2):
        assert clique(g, h & j, ell)
    for v in range(len(g)):
        assert sum((h >> v) & 1 for h in sets) == 2


def finite_example(parts, extra):
    g, sets = core(parts)
    ell = sum(parts)
    count = len(g)
    for j in range(extra):
        g.append(0)
        for u in vertices(sets[j % 3]):
            join(g, u, count + j)
    n = len(g)
    all_vertices = (1 << n) - 1
    assert not clique(g, all_vertices, ell + 2)

    # Greedily attempt every missing pair, with the new vertices first.
    for x, y in combinations(reversed(range(n)), 2):
        if (g[x] >> y) & 1:
            continue
        if not clique(g, g[x] & g[y], ell):
            assert x < count and y < count
            join(g, x, y)

    assert not clique(g, all_vertices, ell + 2)
    for x, y in combinations(range(n), 2):
        if not ((g[x] >> y) & 1):
            assert clique(g, g[x] & g[y], ell)
    for x in range(count, n):
        assert g[x] == sets[(x - count) % 3]
    assert 3 * max(map(int.bit_count, g)) <= max(6 * ell, 2 * n + 3 * ell)
    edge_count = sum(map(int.bit_count, g)) // 2
    assert 0 <= edge_count - extra * 2 * ell <= count * (count - 1) // 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    block_lists = examples = 0
    for ell in range(2, 13):
        for parts in lists(ell):
            pre_core(parts)
            block_lists += 1
            if ell <= 9:
                for extra in (6, 7, 8):
                    finite_example(parts, extra)
                    examples += 1
    print("Pre-cores tested for all ordered lists of sum 2 through 12", block_lists)
    print("Finite graphs saturated and checked for sums 2 through 9", examples)

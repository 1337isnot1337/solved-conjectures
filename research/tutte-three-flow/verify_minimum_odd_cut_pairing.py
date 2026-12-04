"""Exhaustive small cut/pairing and interval-order checks for OP1--OP2."""

from itertools import combinations, permutations, product
from random import Random


def all_pairings(terminals):
    if not terminals:
        yield ()
        return
    u, *rest = terminals
    for i, v in enumerate(rest):
        for matching in all_pairings(rest[:i] + rest[i + 1:]):
            yield ((u, v),) + matching


def crosses(shore, a, b):
    return ((shore >> a) ^ (shore >> b)) & 1


def terminal_mask(vertices):
    return sum(1 << v for v in vertices)


def pair_boundary(shore, matching):
    return sum(crosses(shore, a, b) for a, b in matching)


def cut_table(n, edges):
    return [(s, sum(w for a, b, w in edges if crosses(s, a, b)))
            for s in range(1, (1 << n) - 1, 2)]


def threshold_data(n, terminals, table):
    mask = terminal_mask(terminals)
    beta = min(capacity for s, capacity in table if (s & mask).bit_count() % 2)
    low = [s for s, width in table if width < beta]
    optimum = [s for s, width in table if width == beta and (s & mask).bit_count() % 2]
    blocks = {}
    for v in range(n):
        signature = tuple((s >> v) & 1 for s in low)
        blocks[signature] = blocks.get(signature, 0) | (1 << v)
    blocks = list(blocks.values())
    assert all((a & mask).bit_count() % 2 == 0 for a in blocks)
    for s in optimum:
        assert sum(0 < (s & a) < a for a in blocks) == 1
    return beta, low, optimum, blocks


def verify_pairing(n, terminals, table, physical):
    beta, low, optimum, blocks = threshold_data(n, terminals, table)
    witnesses = []
    for matching in all_pairings(terminals):
        if all(pair_boundary(s, matching) == 0 for s in low) and all(
                pair_boundary(s, matching) == 1 for s in optimum):
            witnesses.append(matching)
    assert witnesses
    if physical:
        assert beta % 2
        for a in blocks:
            for s, t in combinations(optimum, 2):
                assert not all((a & x & y) for x in (s, ~s) for y in (t, ~t))
    return beta, witnesses


def even_subsets(n):
    for size in range(2, n + 1, 2):
        yield from combinations(range(n), size)


def physical_terminals(n, edges):
    degree = [0] * n
    for u, v, w in edges:
        degree[u] += w
        degree[v] += w
    return tuple(i for i, d in enumerate(degree) if d % 2)


def weighted_graphs():
    # All four-site multigraphs of maximum edge multiplicity two, plus
    # larger examples with a fixed random seed and arbitrary terminal parity.
    pairs = list(combinations(range(4), 2))
    for weights in product(range(3), repeat=len(pairs)):
        edges = [(a, b, w) for (a, b), w in zip(pairs, weights) if w]
        yield 4, edges
    rng = Random(375)
    for n in (5, 6, 7, 8):
        for _ in range(15):
            edges = [(a, b, w) for a, b in combinations(range(n), 2)
                     if (w := rng.choice((0, 0, 1, 1, 2, 3, 7)))]
            yield n, edges


def check_graphs():
    instances = physical_rows = even_optima = 0
    for n, edges in weighted_graphs():
        table = cut_table(n, edges)
        if min(c for _, c in table) == 0:
            continue
        physical = physical_terminals(n, edges)
        for terminals in even_subsets(n):
            is_physical = terminals == physical
            beta, _ = verify_pairing(n, terminals, table, is_physical)
            instances += 1
            physical_rows += is_physical
            even_optima += beta % 2 == 0
    return instances, physical_rows, even_optima


def is_interval(order, mask):
    positions = [i for i, v in enumerate(order) if mask & (1 << v)]
    return not positions or positions[-1] - positions[0] + 1 == len(positions)


def check_frontiers(n):
    # Reach every nonempty family of frontiers obtained by imposing rows.
    orders = list(permutations(range(n)))
    rows = []
    for mask in range(1, (1 << n) - 1):
        if mask.bit_count() < 2:
            continue
        rows.append(sum(1 << i for i, order in enumerate(orders) if is_interval(order, mask)))
    full = (1 << len(orders)) - 1
    pending = [full]
    reached = {full}
    strict = equal_limit = 0
    while pending:
        family = pending.pop()
        for row in rows:
            contracted = family & row
            if contracted == family:
                continue
            lhs, rhs = 3 * contracted.bit_count(), 2 * family.bit_count()
            assert lhs <= rhs
            strict += 1
            equal_limit += (lhs == rhs)
            if contracted and contracted not in reached:
                reached.add(contracted)
                pending.append(contracted)
    assert equal_limit
    return len(reached), strict


def check_large_bond_repair():
    # Two K6 graphs with six doubled incidences spread across three owners.
    # Every singleton-capacity five-cut is protected by this cross-clique
    # pairing. The initial signs violate the six-bond between the cliques.
    edges = [(u, v, 1) for i in (0, 6)
             for u, v in combinations(range(i, i + 6), 2)]
    edges.extend((v, v + 6, 2) for v in range(3))
    table = cut_table(12, edges)
    matching = [(v, v + 6) for v in range(6)]
    assert min(c for _, c in table) == 5
    assert all(pair_boundary(s, matching) == 1 for s, c in table if c == 5)
    bad = list(range(6))
    assert any(3 * abs(2 * (s & terminal_mask(bad)).bit_count() - s.bit_count()) > c
               for s, c in table)
    # The order 0,...,11 displays the failed six-bond; alternating within
    # each clique, with opposite phases, also respects the original matching.
    good = terminal_mask((0, 2, 4, 7, 9, 11))
    assert all(3 * abs(2 * (s & good).bit_count() - s.bit_count()) <= c for s, c in table)

    # Keep both the six-bond and a minimum odd singleton. An extra even
    # vertex contracts into site zero and a separate parallel bundle trims.
    expanded = edges + [(0, 12, 20), (0, 1, 20)]
    kept = (terminal_mask(range(6)) | (1 << 12), 1 << 4)
    threshold = 3 * 12 // 2 - 2
    bundles = {}
    for u, v, w in expanded:
        u, v = (0 if u == 12 else u), (0 if v == 12 else v)
        if u != v:
            key = tuple(sorted((u, v)))
            bundles[key] = bundles.get(key, 0) + w
    reduced = []
    for (u, v), w in bundles.items():
        if not any(crosses(s, u, v) for s in kept) and w > threshold + 2:
            w = threshold + 1 + (w - threshold - 1) % 2
        reduced.append((u, v, w))
    assert physical_terminals(12, reduced) == tuple(range(12))
    certified = dict(cut_table(12, reduced))
    original = dict(cut_table(13, expanded))
    for s, c in certified.items():
        pulled = original[s | (1 << 12)]  # site zero belongs to every listed shore
        assert c == pulled or min(c, pulled) > threshold
    assert min(certified.values()) == min(original.values()) == 5
    assert certified[(1 << 6) - 1] == 6
    return len(table)


if __name__ == "__main__":
    instances, physical, even_beta = check_graphs()
    print(f"{instances:,} weighted terminal systems, {physical:,} physical odd sets, "
          f"{even_beta:,} even minimum terminal-odd capacities.")
    frontiers, tests = check_frontiers(5)
    print(f"{frontiers:,} attainable interval-order families, "
          f"{tests:,} strict constraints checked at the two-thirds bound.")
    print(f"{check_large_bond_repair():,} physical cuts in the six-bond repair and minor fixture.")

"""Verify the four-hole bounds by exact cube arithmetic and physical flows."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb

from verify_ternary_triple_restoration import (
    cotree_test, divergence, has_cycle, integral_test, small_cuts, tree, two_banks,
)


def check_four_cube():
    """Classify all completed triple families; verify the physical overlap implication."""
    full = (1 << 16) - 1
    triples = [15 ^ (1 << i) for i in range(4)]
    blocked = {scope: {w: sum(1 << z for z in range(16) if z & scope == w)
                       for w in range(16) if w & scope == w} for scope in triples}
    options = {s: [(), *((w,) for w in blocked[s]),
                   *((w, w ^ s) for w in blocked[s] if w < (w ^ s))]
               for s in triples}
    quartet_pairs = [set(z) for z in combinations(range(16), 2)
                     if (z[0] ^ z[1]).bit_count() in (1, 4)]
    assert len(quartet_pairs) == 40
    assert not any(all((u ^ v).bit_count() in (1, 4) for u, v in combinations(z, 2))
                   for z in combinations(range(16), 3))
    complete_counts = Counter()
    accepted_counts = Counter()
    smallest_pinned = 8
    for family in product(*(options[s] for s in triples)):
        rules = dict(zip(triples, family))
        actual = completed = 0
        for s, words in rules.items():
            for word in words:
                actual |= blocked[s][word]
                completed |= blocked[s][word] | blocked[s][s ^ word]
        if all(len(words) == 2 for words in family):
            complete_counts[16 - completed.bit_count()] += 1
        assert (full ^ completed).bit_count() != 2
        compatible = True
        for s, t in combinations(triples, 2):
            for x, y in product(rules[s], rules[t]):
                disagreement = (x ^ y) & s & t
                if disagreement.bit_count() == 1:
                    generated = 15 ^ disagreement
                    if (x | y) & generated not in rules[generated]:
                        compatible = False
        if compatible:
            survivors = 16 - actual.bit_count()
            assert survivors >= 6
            for i in range(4):
                side = sum(1 << z for z in range(16) if z >> i & 1)
                for fixed in (side, full ^ side):
                    pinned = (fixed & ~actual).bit_count()
                    assert pinned >= 3
                    smallest_pinned = min(smallest_pinned, pinned)
            accepted_counts[survivors] += 1
    assert complete_counts == {0: 8, 4: 120, 6: 104, 8: 24}
    assert sum(accepted_counts.values()) == 3361
    assert min(accepted_counts) == 6 and smallest_pinned == 3
    print(f"Four-cube: {13**4} triple predicates, {sum(accepted_counts.values())} "
          f"pass the physical overlap conditions, minimum {min(accepted_counts)} "
          f"unrestricted and {smallest_pinned} pinned assignments before a quartet predicate")


def boundary_word(shore, holes):
    scope = word = 0
    for i, (a, b) in enumerate(holes):
        left, right = (shore >> a) & 1, (shore >> b) & 1
        if left != right:
            scope |= 1 << i
            word |= left << i
    return scope, word


def cut_rows(n, ordinary, holes):
    rows = []
    full = (1 << n) - 1
    for shore, boundary in small_cuts(n, ordinary, 3):
        for shore_side in (shore, shore ^ full):
            scope, word = boundary_word(shore_side, holes)
            if scope.bit_count() < 3:
                continue
            incoming = sum((boundary >> i & 1) and (shore_side >> b & 1)
                           for i, (_, b) in enumerate(ordinary))
            width = boundary.bit_count()
            if 2 * width + 5 * incoming < 3 * scope.bit_count():
                rows.append((boundary, scope, word))
    return rows


def check_joins(n, ordinary, holes, rows):
    """Enumerate all parity joins in the small support using its binary cotree."""
    parent, order = tree(n, ordinary)
    branches = {parent[v][1] for v in order[1:]}
    chords = [i for i in range(len(ordinary)) if i not in branches]
    endpoints = sum((1 << a) | (1 << b) for a, b in holes)
    selected = [bd for bd, scope, _ in rows if scope.bit_count() == 3]
    costs = [sum((boundary >> i) & 1 for boundary in selected) for i in range(len(ordinary))]
    least = len(selected)
    counts = {b: Counter() for b, _, _ in rows}
    total_defect = 0
    for choices in range(1 << len(chords)):
        join = 0
        remaining = endpoints
        for pos, i in enumerate(chords):
            if choices >> pos & 1:
                a, b = ordinary[i]
                join |= 1 << i
                remaining ^= (1 << a) | (1 << b)
        for v in reversed(order[1:]):
            if remaining >> v & 1:
                p, i = parent[v]
                join |= 1 << i
                remaining ^= (1 << v) | (1 << p)
        assert remaining == 0
        crosses = [(join & b).bit_count() for b in selected]
        assert all(value in (1, 3) for value in crosses)
        cost = sum(costs[i] for i in range(len(ordinary)) if join >> i & 1)
        assert cost == len(selected) + 2 * crosses.count(3)
        least = min(least, crosses.count(3))
        total_defect += crosses.count(3)
        for b, counts_on_cut in counts.items():
            counts_on_cut[join & b] += 1
    for b, scope, _ in rows:
        counts_on_cut = counts[b]
        assert len(counts_on_cut) == 1 << (b.bit_count() - 1)
        assert len(set(counts_on_cut.values())) == 1
        assert all((pattern.bit_count() - scope.bit_count()) % 2 == 0
                   for pattern in counts_on_cut)
    assert 4 * total_defect == len(selected) * (1 << len(chords))
    return least


def check_five_hole_tails():
    positive = {}
    for m in range(1, 6):
        for width in range(2, 8):
            for incoming in range(width + 1):
                if (width - 2 * incoming) % 3:
                    continue
                triple_capacity = 2 * width + 5 * incoming
                if triple_capacity >= 3 * m:
                    continue
                patterns = sum(comb(width, count) for count in range(m % 2, width + 1, 2)
                               if 3 * count > triple_capacity)
                if patterns:
                    positive[m, width, incoming] = Fraction(patterns, 1 << width)
    assert positive == {(3, 3, 0): Fraction(1, 8), (5, 3, 0): Fraction(1, 8),
                        (5, 6, 0): Fraction(3, 32)}


def girth(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    best = n + 1
    for root in range(n):
        dist, parent = {root: 0}, {root: None}
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if w not in dist:
                    dist[w], parent[w] = dist[v] + 1, v
                    queue.append(w)
                elif w != parent[v]:
                    best = min(best, dist[v] + dist[w] + 1)
    return best


def check_graph(name, data, *, check_cotree=False, check_cyclic=False):
    n, ordinary, holes = data
    edges = ordinary + holes
    assert len(holes) == 4 and len({v for e in holes for v in e}) == 8
    assert len({tuple(sorted(e)) for e in edges}) == len(edges)
    assert Counter(v for edge in edges for v in edge) == dict.fromkeys(range(n), 3)
    unit = divergence(n, ordinary, [1] * len(ordinary))
    assert all(x % 3 == 0 for x in unit)
    target = [5 * (x // 3) for x in unit]
    rows = cut_rows(n, ordinary, holes)
    accepted = []
    for z in range(16):
        signs = [1 if z >> i & 1 else -1 for i in range(4)]
        good = all((z & scope) != word for _, scope, word in rows)
        assert good == integral_test(n, ordinary, holes, signs, target, unit)
        if check_cotree:
            assert good == cotree_test(n, ordinary, holes, signs, target)
        if good:
            accepted.append(z)
    quartet = {(b.bit_count(), w) for b, scope, w in rows if scope == 15}
    join_result = check_joins(n, ordinary, holes, rows)
    if join_result <= 1:
        assert accepted
    if check_cyclic:
        full = (1 << n) - 1
        for shore, boundary in small_cuts(n, edges, 5):
            assert boundary.bit_count() <= 5
            assert not (has_cycle(n, edges, shore) and has_cycle(n, edges, full ^ shore))
    print(f"{name}: n={n}, girth {girth(n, edges)}, {len(accepted)}/16 actual profiles, "
          f"quartet (width,word)={sorted(quartet)}, minimum join defect {join_result}")
    return accepted, quartet


def check_tutte_banks():
    """A girth-twelve cage double with a nonredundant four-hole predicate."""
    from verify_girth_twelve_cap_sections import JUMPS, adjacency
    from verify_ternary_pivot_fixture import check_cyclic_connectivity

    cage = sorted({tuple(sorted((a, (a + jump) % 126)))
                   for a in range(126) for jump in (1, JUMPS[a % len(JUMPS)])})
    chosen = [(5, 6), (9, 62), (12, 13), (21, 22)]
    assert set(chosen) <= set(cage)
    ports = []
    ordinary = []
    for a, b in cage:
        if a == 0:
            ports.append(b - 1)
            continue
        tail, head = (b - 1, a - 1) if b % 2 else (a - 1, b - 1)
        if (a, b) in chosen:
            mid = 125 + chosen.index((a, b))
            ordinary.extend([(tail, mid), (mid, head)])
        else:
            ordinary.append((tail, head))
    size = 129
    ordinary += [(b + size, a + size) for a, b in ordinary]
    ordinary.extend((p, p + size) for p in ports)
    holes = [(i, i + size) for i in range(125, size)]
    n = 2 * size
    edges = ordinary + holes
    graph = adjacency(n, edges)
    assert len(ports) == 3 and all(len(neighbors) == 3 for neighbors in graph)
    tree(n, ordinary)
    length = girth(n, edges)
    assert length >= 10
    sets, cuts = check_cyclic_connectivity(graph, edges)
    unit = divergence(n, ordinary, [1] * len(ordinary))
    assert all(value % 3 == 0 for value in unit)
    target = [5 * (value // 3) for value in unit]
    for signs in product((-1, 1), repeat=4):
        assert integral_test(n, ordinary, holes, signs, target, unit) == (signs != (1,) * 4)
    print(f"Cage double: {n} vertices, girth {length}, cyclic connectivity at least six "
          f"by {cuts} mincuts on {sets} four-sets; 15/16 actual profiles")


def main():
    check_four_cube()
    check_five_hole_tails()
    octagon = [(i, (i + 1) % 8) for i in range(8)]
    _, two = check_graph("Four diameters", (8, octagon, [(i, i + 4) for i in range(4)]),
                         check_cotree=True)
    assert {width for width, _ in two} == {2} and len(two) == 8
    cases = [((3, (0, 1, 2), [(0, 1), (1, 2), (2, 1), (2, 2)]), False),
             ((7, (0, 1, 3), [(1, 1), (2, 2), (3, 3), (1, 2)]), True)]
    for args, cyclic in cases:
        result, words = check_graph(f"Two banks of order {args[0]}", two_banks(*args),
                                    check_cotree=not cyclic, check_cyclic=cyclic)
        assert words == {(3, 15)} and result == list(range(15))
    n, ordinary, holes = two_banks(3, (0, 1, 2), [(0, 1), (1, 2), (2, 1)])
    for i, edge_index in enumerate((0, 2)):
        a, b = ordinary[edge_index]
        ordinary[edge_index] = (a, n + i)
        ordinary.append((n + i, b))
    holes.append((n, n + 1))
    rows = cut_rows(n + 2, ordinary, holes)
    assert len(rows) == 2 and all(scope.bit_count() == 3 for _, scope, _ in rows)
    _, quartet = check_graph("Two three-hole predicates", (n + 2, ordinary, holes),
                             check_cotree=True)
    assert not quartet
    check_tutte_banks()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this checker with Python assertions enabled.")
    main()

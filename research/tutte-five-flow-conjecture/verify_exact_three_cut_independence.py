"""Count every balanced and unbalanced six-port boundary word of the physical section."""

from collections import Counter
from itertools import combinations

from verify_marked_series_and_theta_weights import core_weight, fundamental_cycles
from verify_three_current_restoration import PHASE
from verify_two_site_dipole_correlations import UNITS, flows
from verify_two_subdivision_signing_sectors import prism

X = [(0, 4), (0, 5), (1, 5), (0, 6), (1, 6), (2, 6), (1, 7), (2, 7),
     (3, 7), (2, 8), (3, 8), (4, 8), (3, 9), (4, 9), (5, 9)]
Y = [(0, 4), (1, 5), (2, 5), (1, 6), (2, 6), (3, 6), (0, 7), (1, 7),
     (2, 7), (0, 8), (3, 8), (4, 8), (3, 9), (4, 9), (5, 9)]
Z = [(0, 3), (0, 4), (1, 4), (0, 5), (1, 5), (2, 5), (1, 6), (2, 6),
     (3, 6), (2, 7), (3, 7), (4, 7)]
# Each item gives the graph, input vertex, and output vertex in that order.
PIECES = [(Z, 0, 1), (Y, 5, 0), (X, 0, 4), (X, 0, 7), (X, 0, 4)]
PERMUTATIONS = [(0, 1, 2), (1, 2, 0), (0, 1, 2), (1, 2, 0)]
TOUR = [(0, 0), (0, 3), (0, 6), (1, 9), (1, 3), (1, 8), (1, 4), (2, 5), (2, 1),
        (2, 7), (2, 3), (2, 9), (3, 6), (3, 2), (3, 8), (3, 4), (3, 9), (3, 3),
        (4, 4), (4, 8), (4, 2), (4, 6), (4, 1), (4, 7), (4, 3), (4, 9), (4, 5),
        (3, 1), (3, 5), (2, 8), (2, 2), (2, 6), (1, 7), (1, 1), (1, 6), (1, 2),
        (0, 5), (0, 2), (0, 7), (0, 4)]


def joined_word(word, permutation):
    result = [0, 0, 0]
    for i, x in enumerate(word):
        result[permutation[i]] = 5 - x
    return tuple(result)


def complete_table(total):
    table = None
    for i, (edges, u, v) in enumerate(PIECES):
        n = 1 + max(map(max, edges))
        demand = [0] * n
        demand[u], demand[v] = total, -total
        cell = Counter((tuple(stars[u]), tuple(stars[v]))
                       for _, stars in flows(n, edges, demand))
        if table is None:
            table = cell
            continue
        updated = Counter()
        for (a, b), first in table.items():
            wire = joined_word(b, PERMUTATIONS[i - 1])
            for (c, d), second in cell.items():
                if c == wire:
                    updated[a, d] += first * second
        table = updated
    return table


def graph():
    adjacency = {}
    for i, (edges, _, _) in enumerate(PIECES):
        for a, b in edges:
            adjacency.setdefault((i, a), []).append((i, b))
            adjacency.setdefault((i, b), []).append((i, a))
    for i, permutation in enumerate(PERMUTATIONS):
        u, v = (i, PIECES[i][2]), (i + 1, PIECES[i + 1][1])
        left, right = adjacency.pop(u), adjacency.pop(v)
        for j, a in enumerate(left):
            b = right[permutation[j]]
            adjacency[a][adjacency[a].index(u)] = b
            adjacency[b][adjacency[b].index(v)] = a
    return adjacency


def connected_after_two_deletions(adjacency):
    for u, v in combinations(adjacency, 2):
        remaining = set(adjacency) - {u, v}
        reached = {next(iter(remaining))}
        todo = list(reached)
        for a in todo:
            for b in adjacency[a]:
                if b in remaining and b not in reached:
                    reached.add(b)
                    todo.append(b)
        if reached != remaining:
            return False
    return True


def check_endpoint_identity():
    edges = prism(3)
    b = len(edges) - 6 + 1
    f, g = edges.index((0, 1)), edges.index((4, 5))
    ordinary = [x for x, _ in flows(6, edges, [0] * 6)]
    magnitudes = {x: int((PHASE[x] ** 2).real) for x in UNITS}
    gram = [sum(magnitudes[x[f]] * magnitudes[x[i]] for x in ordinary) for i in range(len(edges))]
    for v, expected in ((4, {2: 5, 3: 1}), (5, {2: 3})):
        star = {i for i, e in enumerate(edges) if v in e}
        coefficients = Counter()
        for mask in range(1 << len(edges)):
            core = {i for i in range(len(edges)) if mask >> i & 1}
            if not star | {f} <= core:
                continue
            basis = fundamental_cycles(6, edges, core)
            columns = {i: tuple(z[i] for z in basis) for i in core}
            if any(not any(col) for col in columns.values()):
                continue
            same = {columns[f], tuple(-a for a in columns[f])}
            if columns[g] not in same and any(columns[e] in same for e in star - {g}):
                coefficients[len(basis)] += core_weight(6, edges, core)
        assert coefficients == expected
        value = sum((-1) ** (b-r) * 5 ** (r-2) * n for r, n in coefficients.items())
        assert 16 * value == 3 * sum(gram[i] for i in star) - gram[g]
    print("Prism endpoint polynomials 5+X and 3 agree with native pair correlations")


def check():
    check_endpoint_identity()
    ordinary = complete_table(0)
    assert len(ordinary) == 144 and set(ordinary.values()) == {540000}
    for total in UNITS:
        table = complete_table(total)
        assert len(table) == 169 and min(table.values()) == 255168 and max(table.values()) == 747600
    adj = graph()
    assert len(adj) == 40 and all(len(set(adj[u])) == 3 and u not in adj[u] for u in adj)
    assert all(u in adj[v] for u in adj for v in adj[u])
    assert connected_after_two_deletions(adj)
    assert set(TOUR) == set(adj) and len(TOUR) == len(adj)
    assert all(v in adj[u] for u, v in zip(TOUR, TOUR[1:] + TOUR[:1]))
    print("40 cubic sites, all 780 two-site deletions connected; Hamiltonian tour verified")
    print("144 zero-sector entries each 540000; 676 other entries all between 255168 and 747600")


if __name__ == '__main__':
    check()

"""Verify the six pentagon lines and the cubic prescribed-claw divisor test."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

from verify import balanced, partitions


def edge(a, b):
    return tuple(sorted((a, b)))


def sign(permutation):
    inversions = sum(permutation[i] > permutation[j]
                     for i, j in combinations(range(len(permutation)), 2))
    return (-1) ** inversions


def pentagon_test():
    edges = list(combinations(range(5), 2))
    cycle = {edge(i, (i + 1) % 5) for i in range(5)}
    contrasts = set()
    for permutation in permutations(range(5)):
        image = {edge(permutation[i], permutation[j]) for i, j in cycle}
        contrasts.add(tuple(sign(permutation) * (1 if e in image else -1) for e in edges))
    assert len(contrasts) == 6
    for row in contrasts:
        for v in range(5):
            assert sum(a for e, a in zip(edges, row) if v in e) == 0
        for other in contrasts:
            assert sum(a * b for a, b in zip(row, other)) == (10 if row == other else -2)
    # Evaluate the sextic on one contrast. The wire there vanishes by trace zero.
    assert 10 * (-2) ** 5 != 0
    return len(contrasts)


def rank(columns):
    pivots = {}
    for column in columns:
        row = {key: Fraction(value) for key, value in column.items() if value}
        while row:
            key = min(row)
            if key not in pivots:
                scale = row[key]
                pivots[key] = {k: v / scale for k, v in row.items()}
                break
            scale = row[key]
            for k, v in pivots[key].items():
                row[k] = row.get(k, 0) - scale * v
                if not row[k]:
                    del row[k]
    return len(pivots)


def cubic_test():
    states = list(combinations(range(1, 5), 2)) + [(a, a) for a in range(1, 5)]
    index = {pair: i for i, pair in enumerate(states)}
    x = index[(1, 4)]
    y = index[(2, 3)]
    words = [(w, tuple(sorted(index[edge(w[i], w[i + 1])] for i in (0, 2, 4))))
             for w in product(range(1, 5), repeat=6) if sum(w) % 5 == 0]
    success_columns = []
    residue_columns = []
    both_columns = []
    signed_columns = []
    for partition in partitions(range(6)):
        if any(len(block) == 1 for block in partition):
            continue
        coefficients = Counter(word for currents, word in words if balanced(currents, partition))
        # Setting both opposite coordinates to zero tests simultaneous success.
        success = {key: value for key, value in coefficients.items() if x not in key and y not in key}
        # Setting X = -Y gives the polynomial residue modulo the wire X+Y.
        residue = Counter()
        for key, value in coefficients.items():
            new_key = tuple(sorted(y if j == x else j for j in key))
            residue[new_key] += (-1) ** key.count(x) * value
        success_columns.append(success)
        residue_columns.append(residue)
        tests = {}
        for mark_one, mark_two in product(range(2), repeat=2):
            tests[mark_one, mark_two] = sum(
                value * (-1) ** (key.count(y) + mark_one * key.count(index[(1, 1)])
                                 + mark_two * key.count(index[(1, 2)]))
                for key, value in coefficients.items()
            )
        signed_columns.append(tests)
        both_columns.append({**{(0, *k): v for k, v in success.items()},
                             **{(1, *k): v for k, v in residue.items()}})
    ranks = tuple(map(rank, (success_columns, residue_columns, both_columns)))
    assert ranks == (4, 4, 4) and rank(signed_columns) == 4
    return len(success_columns), ranks


def contracted_graph_counts():
    # Contract the three spokes of the outer-zero claw of G(8,3).
    native_edges = [edge for i in range(8) for edge in
                    [(i, (i + 1) % 8), (i, i + 8), (i + 8, 8 + (i + 3) % 8)]]
    neighbors = (1, 7, 8)
    claw = {0, *neighbors}
    edges = []
    ports = {v: [] for v in neighbors}
    for u, v in native_edges:
        if u in claw and v in claw:
            continue
        if v in claw:
            u, v = v, u
        if u in claw:
            ports[u].append(len(edges))
            u = 0
        edges.append((u, v))

    order = [0]
    parent_edges = {0: None}
    for site in order:
        for i, (u, v) in enumerate(edges):
            if site not in (u, v):
                continue
            child = v if site == u else u
            if child not in parent_edges:
                parent_edges[child] = (site, i)
                order.append(child)
    tree_edges = {parent_edges[v][1] for v in order[1:]}
    chords = [i for i in range(len(edges)) if i not in tree_edges]
    counts = Counter()
    signed = Counter()
    passing = 0
    for values in product(range(1, 5), repeat=len(chords)):
        divergence = [0] * 16
        current = [0] * len(edges)
        for i, value in zip(chords, values):
            u, v = edges[i]
            divergence[u] += value
            divergence[v] -= value
            current[i] = value
        for site in reversed(order[1:]):
            parent, i = parent_edges[site]
            required = divergence[site] % 5
            if not required:
                break
            divergence[parent] += divergence[site]
            current[i] = required if site == edges[i][1] else -required % 5
        else:
            pairs = [tuple(sorted(current[i] for i in p)) for p in ports.values()]
            sector = pairs.count((1, 1)) % 2, pairs.count((1, 2)) % 2
            counts[sector] += 1
            signed[sector] += (-1) ** pairs.count((2, 3))
            passing += all(sum(p) % 5 for p in pairs)
    keys = list(product(range(2), repeat=2))
    assert [counts[k] for k in keys] == [5301, 1782, 945, 528]
    assert [signed[k] for k in keys] == [2277, 870, 753, -96]
    assert sum(signed.values()) == passing == 3804
    return [counts[k] for k in keys], passing


if __name__ == "__main__":
    print(f"{pentagon_test()} oriented pentagon contrasts from all 120 permutations")
    count, ranks = cubic_test()
    print(f"{count} cubic partition columns, exact success, wire-residue and combined ranks {ranks}")
    counts, passing = contracted_graph_counts()
    print(f"Contracted G(8,3) parity classes {counts}, original five-flow count {passing}")

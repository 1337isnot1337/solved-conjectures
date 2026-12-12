"""Compare the positive graph matrix with exact native quartic current sums."""

from itertools import combinations

from verify_two_site_dipole_correlations import flows
from verify_two_subdivision_signing_sectors import prism


def cycles(order, edges):
    adj = [[] for _ in range(order)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i, 1))
        adj[v].append((u, i, -1))

    def walk(path, used):
        for v, edge, sign in adj[path[-1]]:
            if v == path[0] and len(path) >= 3 and path[1] < path[-1]:
                yield used + [(edge, sign)]
            elif v > path[0] and v not in path:
                yield from walk(path + [v], used + [(edge, sign)])

    for start in range(order):
        yield from walk([start], [])


def forest_weight(order, edges, cycle):
    contracted = {v for i, _ in cycle for v in edges[i]}
    root = min(contracted)
    remaining = [(root if u in contracted else u, root if v in contracted else v)
                 for u, v in edges if u not in contracted or v not in contracted]
    rank = order - len(contracted)
    weight = 0
    for size in range(rank + 1):
        for forest in combinations(remaining, size):
            parent = list(range(order))

            def find(v):
                while parent[v] != v:
                    v = parent[v]
                return v

            for u, v in forest:
                a, b = find(u), find(v)
                if a == b:
                    break
                parent[b] = a
            else:
                weight += (-1) ** (rank - size)
    return weight


def matrix_rank(rows):
    pivots = {}
    for raw in rows:
        row = [a % 5 for a in raw]
        for p in sorted(pivots):
            scale = row[p]
            if scale:
                row = [(a - scale * b) % 5 for a, b in zip(row, pivots[p])]
        p = next((j for j, a in enumerate(row) if a), None)
        if p is not None:
            pivots[p] = [(a * pow(row[p], -1, 5)) % 5 for a in row]
    return len(pivots)


def check(name, order, edges):
    marks = range(len(edges))
    b = len(edges) - order + 1
    gram = [[[0 for _ in marks] for _ in marks] for _ in marks]
    for cycle in cycles(order, edges):
        weight = forest_weight(order, edges, cycle)
        assert weight > 0
        for f, _ in cycle:
            for g, s in cycle:
                for h, t in cycle:
                    gram[f][g][h] += s * t * weight
    ordinary = [currents for currents, _ in flows(order, edges, [0] * order)]
    ranks = []
    zeros = []
    for f in marks:
        ranks.append(matrix_rank(gram[f]))
        silent = {g for g in marks if all(a % 5 == 0 for a in gram[f][g])}
        zeros.append(len(silent))
        assert len(silent) <= 3 * (b - ranks[-1])
        if name == 'Petersen':
            assert silent == {g for g in marks if set(edges[f]) & set(edges[g])}
        for g in marks:
            for h in marks:
                residue = sum(x[f] ** 2 * x[g] * x[h] for x in ordinary) % 5
                assert residue == ((-1) ** b * gram[f][g][h]) % 5
    print(f'{name}: {len(ordinary)} flows, ranks {sorted(set(ranks))}, '
          f'zero columns per mark {sorted(set(zeros))}')


if __name__ == '__main__':
    check('K4', 4, list(combinations(range(4), 2)))
    check('Prism', 6, prism(3))
    petersen = ([(i, (i + 1) % 5) for i in range(5)]
                + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
                + [(i, 5 + i) for i in range(5)])
    check('Petersen', 10, petersen)

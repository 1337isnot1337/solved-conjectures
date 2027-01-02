"""Exact six-port identities and independent flow enumeration, using Python 3."""

from collections import Counter
from itertools import combinations, permutations, product

UNITS = (1, 2, 3, 4)
TYPES = ((1, 1, 4), (1, 2, 3), (2, 2, 2), (3, 4, 4))
A, B, C, R = range(4)


def partitions(n):
    if n == 0:
        yield ()
        return
    for blocks in partitions(n - 1):
        yield blocks + ((n - 1,),)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block + (n - 1,),) + blocks[i + 1:]


def ordinary(a):
    return a, a, (-2 * a) % 5


def negate(triple):
    return tuple(-x % 5 for x in triple)


def check_columns():
    def score(left, right):
        return sum(all(sum(word[i] for i in block) % 5 == 0 for block in parts)
                   for lword in permutations(left) for rword in permutations(right)
                   for word in (lword + rword,))

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    count = 0
    equal = ((-1, 1, 0), (1, -1, 0), (0, 3, -3), (-1, 0, 1))
    linear = ((1, -2, 1), (-1, 2, -1), (3, -6, 3), (0, 0, 0))
    for parts in partitions(6):
        if min(map(len, parts)) < 2:
            continue
        count += 1
        o = [score(ordinary(1), ordinary(j)) for j in UNITS]
        assert o[1] == o[2]
        three = (o[0], o[1], o[3])
        p = [[score(x, negate(y)) for y in TYPES] for x in TYPES]
        assert p[R][C] == p[C][R]
        assert p[R][C] - p[R][R] == o[0] - o[3]
        assert p[R][C] - 3 * p[R][R] + 2 * p[C][C] == 3 * (o[0] - o[1] - o[2] + o[3])
        for j in range(4):
            assert p[R][j] - p[C][j] == dot(equal[j], three)
            assert p[A][j] - 2 * p[B][j] + p[C][j] == dot(linear[j], three)
    assert count == 41
    return count


def flows(n, edges, demand):
    """Use chord residues as independent coordinates, then solve along the tree."""
    adjacent = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adjacent[u].append((v, i))
        adjacent[v].append((u, i))
    order = [0]
    parent = {0: None}
    for u in order:
        for v, i in adjacent[u]:
            if v not in parent:
                parent[v] = u, i
                order.append(v)
    assert len(order) == n
    tree = {p[1] for p in parent.values() if p is not None}
    chords = sorted(set(range(len(edges))) - tree)
    for free in product(UNITS, repeat=len(chords)):
        residual = demand.copy()
        values = [0] * len(edges)
        for i, a in zip(chords, free):
            u, v = edges[i]
            residual[u] -= a
            residual[v] += a
            values[i] = a
        for v in reversed(order[1:]):
            u, i = parent[v]
            required = residual[v] % 5
            if not required:
                break
            values[i] = required if edges[i][0] == v else -required % 5
            residual[u] += required
        else:
            assert residual[0] % 5 == 0
            stars = [[] for _ in range(n)]
            for (u, v), a in zip(edges, values):
                stars[u].append(a)
                stars[v].append(-a % 5)
            yield values, stars


def separating_bonds(n, edges, start, end):
    def connected(bank):
        reached = {next(iter(bank))}
        while True:
            new = reached | {v for u, v in edges if u in reached and v in bank}
            new |= {u for u, v in edges if v in reached and u in bank}
            if new == reached:
                return reached == bank
            reached = new

    vertices = set(range(n))
    allowed = sorted(vertices - {start, end})
    for bits in product((0, 1), repeat=len(allowed)):
        shore = {start} | {v for v, keep in zip(allowed, bits) if keep}
        if connected(shore) and connected(vertices - shore):
            yield [(i, 1 if u in shore else -1) for i, (u, v) in enumerate(edges)
                   if (u in shore) != (v in shore)]


def check_graph(n, edges, test_cuts=False):
    zero = [0] * n
    ordinary_rows = [tuple(next(a for a in star if star.count(a) == 2) for star in stars)
                     for _, stars in flows(n, edges, zero)]
    total = len(ordinary_rows)
    row_sums = [total] * n
    cut_instances = 0
    for u, v in combinations(range(n), 2):
        demand = zero.copy()
        demand[u], demand[v] = 1, -1
        gates = Counter()
        for values, stars in flows(n, edges, demand):
            left = TYPES.index(tuple(sorted(stars[u])))
            right = TYPES.index(tuple(sorted(negate(stars[v]))))
            gates[left, right] += 4
            if test_cuts and (left, right) == (C, C):
                bounds = list(separating_bonds(n, edges, u, v))
                # Normalize to coherent source currents 1, by multiplying by 3.
                words = [[(3 * sign * values[i]) % 5 for i, sign in bond]
                         for bond in bounds]
                low = [j for j, word in enumerate(words) if sum(4 - a for a in word) <= 1]
                heavy = [j for j, word in enumerate(words) if all(a == 3 for a in word)]
                assert low and heavy
                for j, k in product(low, heavy):
                    assert len({i for i, _ in bounds[j]} & {i for i, _ in bounds[k]}) <= 1
                cut_instances += 1
        relative = Counter(row[u] * pow(row[v], -1, 5) % 5 for row in ordinary_rows)
        x = 3 * gates[R, C] - gates[R, R]
        y = gates[R, C] - gates[R, R] + 6 * gates[C, C]
        assert gates[R, C] == gates[C, R]
        assert x == relative[1] - relative[4]
        assert y == relative[1] + relative[4] - relative[2] - relative[3]
        if (u, v) in edges or (v, u) in edges:
            assert gates[R, C] == 0
            assert total == 3 * gates[R, R] - 6 * gates[C, C]
        row_sums[u] += x
        row_sums[v] += x
    assert not any(row_sums)
    if test_cuts:
        assert not total and cut_instances > 0
    return total, cut_instances


if __name__ == "__main__":
    print("Partition columns:", check_columns())
    tet = list(combinations(range(4), 2))
    prism = [(i, (i + 1) % 3) for i in range(3)]
    prism += [(u + 3, v + 3) for u, v in prism] + [(i, i + 3) for i in range(3)]
    petersen = [(i, (i + 1) % 5) for i in range(5)]
    petersen += [(i + 5, (i + 2) % 5 + 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    cut_tet = [e for e in tet if e != (0, 1)] + [(0, 4), (4, 1)]
    bridged = cut_tet + [(u + 5, v + 5) for u, v in cut_tet] + [(4, 9)]
    for name, n, graph in (("K4", 4, tet), ("prism", 6, prism),
                            ("Petersen", 10, petersen), ("bridged pair", 10, bridged)):
        print(name, check_graph(n, graph, name == "bridged pair"))

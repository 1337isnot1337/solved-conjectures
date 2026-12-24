"""Check the two-block count, floor inequality and a concrete #501 obstruction. Python 3.10+."""

from itertools import combinations, permutations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")


def f(x):
    return (x - 1) // 2


def count_checks():
    cases = 0
    for k in range(3, 31):
        # k labels per side imply equal counts of same-side pairs.
        for same in range(k // 2 + 1):
            cross = k - 2 * same
            for c, d in product(range(same + 1), repeat=2):
                if cross + 2 * (c + d) > k - 2:
                    continue
                assert same - c >= 1 and same - d >= 1
                cases += 1
    print("Feasible endpoint/excursion counts", cases)
    cases = 0
    for x, y in product(range(5, 81), repeat=2):
        for a, g, d in product((0, 1), (0, 1), (1, 2)):
            # e=d is the worst possible weight change.
            assert max(x + 1 + a, y + d) < x + y + g
            assert f(x + 1 + a) + f(y + d) - d <= f(x + y + g)
            cases += 1
    print("Splice inequalities", cases)


def edge(u, v):
    return tuple(sorted((u, v)))


def cycle_edges(p):
    assert len(p) >= 3 and len(set(p)) == len(p)
    return [edge(a, b) for a, b in zip(p, p[1:] + p[:1])]


def open_cycle(cycles, a, b):
    """Remove one cycle using ab. Return its other arc from a to b."""
    p = next(p for p in cycles if edge(a, b) in cycle_edges(p))
    cycles.remove(p)
    i = p.index(a)
    q = p[i:] + p[:i]
    if q[1] == b:
        q = [a] + q[:0:-1]
    assert q[-1] == b
    return q


def partition(cycles, E):
    assert Counter(e for p in cycles for e in cycle_edges(p)) == Counter(E)


def splice_example(E, across):
    # Build an apex partition on X from seven cyclic orders in each block.
    # The apex replaces three edges of each block in distinct cycles.
    apex = (-1, 0)
    orders = [list(range(15)), [0, 2, 5, 6, 7, 10, 12, 13, 11, 9, 8, 4, 3, 1, 14, 15]]
    X = []
    halves = []
    for i, order in enumerate(orders):
        m = len(order) - 1
        zigzag = [0] + [x for t in range(1, 8) for x in (-t, t)]
        cycles = [
            [(i, order[m])] + [(i, order[(x + r) % m]) for x in zigzag[:m]]
            for r in range(7)
        ]
        halves.append(open_cycle(cycles, (i, 6), (i, 7)))
        for j in range(3):
            X.append([apex] + open_cycle(cycles, (i, j), (i, j + 3)))
        X.extend(cycles)
    X.append([(1, j) for j in [0, 1, 4, 5, 2, 3]])
    X.extend([halves[0] + halves[1][::-1], [(0, 6), (0, 7), (1, 6), (1, 7)]])
    XE = {e for e in E if e[1][0] < 2} | {edge(apex, u) for u in across}
    assert len(X) == 15 == f(32)
    partition(X, XE)
    paths = {}
    finished = []
    for p in X:
        if apex not in p:
            finished.append(p)
            continue
        assert p[0] == apex
        u, v = across[p[1]], across[p[-1]]
        assert u[0] == 2 and v[0] == 3 and u[1] == v[1]
        paths[u[1]] = [u] + p[1:] + [v]
    assert set(paths) == set(range(6))
    assert set(paths[2]).isdisjoint(paths[5])

    # Retain indices 0,1,3,4. Use all four A--B edges once.
    Y = {e for e in E if e[0][0] >= 2}
    for j, (p, q) in zip((0, 1, 3, 4), product((6, 7), repeat=2)):
        route = [(2, j), (2, p), (3, q), (3, j)]
        for u, v in zip(route, route[1:]):
            Y.remove(edge(u, v))
        finished.append(paths[j] + route[-2:0:-1])
    for j in (2, 5):
        Y.add(((2, j), (3, j)))

    # Short certificates for the two residual blocks with a temporary 25
    # closure edge in each. Each hexadecimal digit denotes a local vertex.
    codes = [
        [
            "46dc27905b18ea",
            "a7d0e6cb854293",
            "6780ba9ced2135",
            "207e5ca1d9b4863",
            "8a51c3e4db269",
            "eb3da28c049571",
            "d52e910a6b7c438",
        ],
        [
            "c7b6f3d4a9e1025",
            "93127f8da5e0",
            "0aec18b53294",
            "b1d076af54e38c2",
            "58a34be2fd6c9",
            "2acbde789f05164",
            "3cfb08419625d7",
            "c4f1a756e82d9b30",
        ],
    ]
    residual = []
    arcs = []
    for i, rows in enumerate(codes, 2):
        cycles = [[(i, int(c, 16)) for c in row] for row in rows]
        arcs.append(open_cycle(cycles, (i, 2), (i, 5)))
        residual.extend(cycles)
    join = arcs[0] + arcs[1][::-1]
    partition(residual + [join], Y)
    assert len(residual) + 1 == 14 <= f(31)
    # Both artificial edges lie in one cycle. Expand them together.
    finished.extend(residual)
    finished.append(arcs[0] + paths[5][1:-1] + arcs[1][::-1] + paths[2][-2:0:-1])
    partition(finished, E)
    assert len(finished) == 27 <= f(62)
    print("Exact partitions: 15 apex cycles, 14 residual cycles, 27 final cycles")


def construct():
    sizes = (15, 16, 15, 16)
    V = {(i, v) for i, n in enumerate(sizes) for v in range(n)}
    E = set()
    for i, n in enumerate(sizes):
        E.update(((i, u), (i, v)) for u, v in combinations(range(n), 2))
        missing = (
            [(0, 3), (1, 4), (2, 5)]
            if n == 15
            else [(6, 8), (7, 9), (10, 11), (12, 13), (14, 15)]
        )
        for u, v in missing:
            E.remove(((i, u), (i, v)))
        # A cut splitting this block already costs at least thirteen.
        assert min(s * (n - s - 1) for s in range(1, n // 2 + 1)) >= 13
    for i, j, r in product(range(2), range(2), range(3)):
        E.add(((i, 3 * j + r), (2 + j, 3 * i + r)))
    for i, p, q in product((0, 2), (6, 7), (6, 7)):
        E.add(((i, p), (i + 1, q)))
    degree = Counter(v for e in E for v in e)
    assert set(degree) == V and all(d % 2 == 0 for d in degree.values())
    assert all(u < v for u, v in E)

    def cut(blocks):
        ret = []
        for u, v in E:
            if (u[0] in blocks) != (v[0] in blocks):
                ret.append((u, v) if u[0] in blocks else (v, u))
        return ret

    counts = Counter()
    for partition in ({0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}):
        boundary = cut(partition)
        counts[len(boundary)] += 1
        ends = [len(set(side)) for side in zip(*boundary)]
        if len(partition) == 1:
            assert ends == [8, 8] and len(boundary) == 10
        if partition == {0, 1}:
            assert ends == [12, 12] and len(boundary) == 12
    assert counts == {10: 4, 12: 1, 14: 2}
    assert f(31 + 2) + f(31) == 31 > f(len(V)) == 30
    print("Example", len(V), "vertices,", len(E), "edges, quotient cuts", counts)
    splice_example(E, dict(cut({0, 1})))
    # Check every all-cross Y pairing and every choice of two omissions.
    # Use a different A--B edge for each retained pair.
    links = list(product((6, 7), repeat=2))
    instances = 0
    for permutation in permutations(range(6)):
        for keep in combinations(range(6), 4):
            taken = set()
            for i, (p, q) in zip(keep, links):
                path = [(2, i), (2, p), (3, q), (3, permutation[i])]
                assert len(set(path)) == 4
                for u, v in zip(path, path[1:]):
                    e = edge(u, v)
                    assert e in E and e not in taken
                    taken.add(e)
            instances += 1
    assert instances == 10800
    print("All-cross pairings with two omissions routed", instances)


if __name__ == "__main__":
    count_checks()
    construct()

"""Check local line-counting implications with exact distances 2, 3, 4."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

SHORT, MID, LONG = 2, 3, 4
stats = Counter()


def check(n, values):
    vertices = range(n)
    pairs = list(combinations(vertices, 2))
    d = [[0] * n for _ in vertices]
    for (u, v), t in zip(pairs, values, strict=True):
        d[u][v] = d[v][u] = t
    line = {}
    by = defaultdict(list)
    for u, v in pairs:

        def on(i):
            a, b, c = sorted((d[u][v], d[u][i], d[v][i]))
            return a + b == c

        points = frozenset(i for i in vertices if on(i))
        line[u, v] = line[v, u] = points
        by[d[u][v], points].append((u, v))
    stats["metrics"] += 1
    for (t, points), edges in by.items():
        if t == MID:
            assert len(edges) == 1 and len(points) == 2
            continue
        if len(edges) < 2:
            continue
        for e, f in combinations(edges, 2):
            u, v = e
            x, y = f
            if len(set(e + f)) < 4:
                assert t == SHORT
                b, c = set(e) ^ set(f)
                assert d[b][c] == LONG
                continue
            expected = [SHORT, LONG] if t == SHORT else [SHORT, SHORT]
            assert sorted([d[u][x], d[u][y]]) == expected
            assert sorted([d[v][x], d[v][y]]) == expected
            if t == SHORT and d[u][x] == SHORT:
                x, y = y, x
            cross = line[u, x]
            assert set(e + f) <= cross
            for g in edges:
                if not set(g) & set(e + f):
                    assert not set(g) <= cross
                    stats["third pair separated"] += 1
        if t != LONG:
            continue
        for e in edges:
            for x, y in edges:
                if e == (x, y):
                    continue
                for u, v in (e, e[::-1]):
                    defect = {i for i in vertices if MID in (d[x][i], d[y][i])}
                    bad = {i for i in vertices if d[x][i] != SHORT or d[y][i] != SHORT}
                    for a in vertices:
                        if d[u][a] != SHORT:
                            continue
                        for z, w in by[SHORT, line[u, a]]:
                            if {z, w} == {u, a}:
                                continue
                            if a in (z, w):
                                other = w if z == a else z
                                if other != v:
                                    assert a in defect or other in defect
                                    stats["fork with a repeated long line"] += 1
                            if a in bad or a in (z, w) or u in (z, w):
                                continue
                            if d[u][z] != LONG:
                                z, w = w, z
                            assert d[u][z] == LONG and d[a][w] == LONG
                            assert z == v or z in defect or w in bad
                            stats["disjoint edge cover"] += 1
                            if z != v:
                                stats["nontrivial cover"] += 1


def complete(n, fixed):
    """Fill every unconstrained pair, including all intermediate labels."""
    pairs = list(combinations(range(n), 2))
    assert set(fixed) <= set(pairs)
    free = [e for e in pairs if e not in fixed]
    for row in product((SHORT, MID, LONG), repeat=len(free)):
        data = fixed | dict(zip(free, row, strict=True))
        check(n, [data[e] for e in pairs])


def check_witnesses():
    # u,v,x,y have indices 0,1,2,3. Two disjoint long generators force
    # the four short cross pairs. Equality of lines is tested inside check.
    core = {
        (0, 1): LONG,
        (2, 3): LONG,
        (0, 2): SHORT,
        (0, 3): SHORT,
        (1, 2): SHORT,
        (1, 3): SHORT,
    }
    start = stats["metrics"]
    # Fork with distinct a=4, w=5. The a=x,y cases use only five points.
    complete(6, core | {(0, 4): SHORT, (4, 5): SHORT, (0, 5): LONG})
    assert stats["metrics"] - start == 3**6
    # Disjoint short generators ua and zw. The z=v case is immediate.
    # Put a=4, z=5, w=6, with a short to x,y and order z,w as in the proof.
    complete(
        7,
        core
        | {
            (0, 4): SHORT,
            (2, 4): SHORT,
            (3, 4): SHORT,
            (5, 6): SHORT,
            (0, 5): LONG,
            (4, 6): LONG,
            (0, 6): SHORT,
            (4, 5): SHORT,
        },
    )
    assert stats["metrics"] - start == 3**6 + 3**7
    print("Checked 729 fork completions and 2,187 disjoint-edge completions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for n in range(2, 6):
        for values in product((SHORT, MID, LONG), repeat=n * (n - 1) // 2):
            check(n, values)
    assert stats["metrics"] == 59808
    print("All 59,808 labelled assignments through order five passed.")
    check_witnesses()
    # Force simultaneous short and long line collisions, including the two
    # ways the disjoint edge can meet the small cover.
    special = {(0, 1): LONG, (2, 3): LONG, (0, 5): LONG, (4, 6): LONG}
    for additions in [{(2, 5): MID, (1, 5): LONG}, {(2, 6): LONG, (2, 5): LONG, (1, 6): LONG}]:
        fixed = special | additions
        check(7, [fixed.get(e, SHORT) for e in combinations(range(7), 2)])
    for n in (6, 8, 10, 12):
        # Disjoint long matching, all other distances short.
        check(n, [LONG if i // 2 == j // 2 else SHORT for i, j in combinations(range(n), 2)])
        # Short matching with a common line.
        check(n, [SHORT if i % 2 != j % 2 else LONG for i, j in combinations(range(n), 2)])
    rng = Random(304)
    for n in range(6, 11):
        for _ in range(1000):
            check(n, rng.choices((SHORT, MID, LONG), weights=(7, 1, 2), k=n * (n - 1) // 2))
    assert all(
        stats[k]
        for k in (
            "fork with a repeated long line",
            "third pair separated",
            "disjoint edge cover",
            "nontrivial cover",
        )
    )
    print(dict(stats))

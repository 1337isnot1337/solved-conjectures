"""Exact checks for the interval argument and the mixed path tests."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys


def scalar_bounds():
    # The diagonal and two off-diagonal tests for 28 (49 C / 4 - C^2) + 94 J.
    assert 343 + 94 < 28 * 24
    h = 343 * 2 + 94 - 28 * 26
    assert h == 52 < 28 * 2
    assert [m for m in range(23) if abs(325 - 28*m) <= h] == list(range(10, 14))
    assert [m for m in range(23) if abs(94 - 28*m) <= h] == list(range(2, 6))
    assert (3*h + 6*94) // 56 == 12
    assert 3*11 - (12-3) > 22
    assert 5*9 > 2*22
    assert all((14-a) + (14-(22-a)) < 8 for a in range(8, 15))
    assert [a for a in range(9, 16) if 84 % a == 84 % (24-a) == 0] == [12]
    # Scale by two in the half-integer column test.
    assert -1 + 13 > 4
    # Enlarged interval. Bound H, then rule out a defective diagonal.
    assert 343*25+28 < 14*25**2
    assert 343**2 < 4*28*1051
    assert 343 + 94 + 14 < 28*24
    residues = [min((7*a+14+28*i)**2 for i in range(-2, 2)) for a in range(-1, 3)]
    assert residues == [49, 196, 49, 0]
    for exception in (-1, 2):
        ones = 22-exception
        lower = residues[exception+1]+ones*49+(82-ones)*196-84*16
        assert lower > 1051*14 - 4*(1051-14)
    assert [m for m in range(23) if abs(325 - 28*m) <= 66] == list(range(10, 14))
    assert [m for m in range(23) if abs(94 - 28*m) <= 66] == list(range(1, 6))
    assert (720 + 3*14)//56 == 13 and 33-(13-3) > 22
    print("local inequalities, gap and column bounds passed")


def lines():
    # Starting from the unlabelled line graph, recover all its large cliques.
    labels = [set(p) for p in combinations(range(14), 2) if p[0] ^ 1 != p[1]]
    E = [{j for j, y in enumerate(labels) if i != j and x & y}
         for i, x in enumerate(labels)]
    assert len(E) == 84
    pairs = Counter()
    large = set()
    for i, row in enumerate(E):
        assert len(row) == 22
        colors = {min(row): 0}
        stack = list(colors)
        while stack:
            j = stack.pop()
            for k in row - E[j] - {j}:
                if k not in colors:
                    colors[k] = 1 - colors[j]
                    stack.append(k)
                assert colors[j] != colors[k]
        assert len(colors) == 22
        for color in (0, 1):
            line = frozenset(j for j in colors if colors[j] == color) | {i}
            assert len(line) == 12
            large.add(line)
        for j in range(i):
            pairs[j in row, len(row & E[j])] += 1
    assert large == {frozenset(i for i, x in enumerate(labels) if a in x)
                     for a in range(14)}
    assert {m for edge, m in pairs if edge} <= set(range(10, 14))
    assert {m for edge, m in pairs if not edge} <= set(range(2, 6))
    print("84 labels, recovered", len(large), "cliques", dict(pairs))


def verify(g):
    k = len(next(iter(g.values())))
    assert len(g) == 1 + k*k//2
    for x, row in g.items():
        assert x not in row and len(row) == k and all(x in g[y] for y in row)
    for x, y in combinations(g, 2):
        assert len(g[x] & g[y]) == 2 - (y in g[x])
    return k


def paths(g, root):
    k = verify(g)
    letters = g[root]
    vertices = set(g) - letters - {root}
    label = {x: frozenset(g[x] & letters) for x in vertices}
    position = {z: x for x, z in label.items()}
    assert len(position) == len(vertices)
    B = {x: g[x] & vertices for x in vertices}
    D = {x: {y for y in B[x] if B[x] & B[y]} for x in vertices}
    T = {x: B[x]-D[x] for x in vertices}
    X = {x: g[x]-D[x] for x in vertices}
    assert all(len(D[x]) == k-4 and len(T[x]) == 2 for x in vertices)
    d = {x: Counter(a for y in D[x] for a in label[y]) for x in vertices}
    for a, b, c in combinations(letters, 3):
        for i, j, l in ((a, b, c), (b, a, c), (c, a, b)):
            if j in g[i] or l in g[i]:
                continue
            x, y = position[frozenset((i, j))], position[frozenset((i, l))]
            if l in g[j]:
                assert 1-d[x][l] == 1-d[y][j] == (y in T[x])
            else:
                z = position[frozenset((j, l))]
                assert 2-d[x][l]-d[y][j]+d[z][i] == 2*(y in T[x])
    for x, y in combinations(vertices, 2):
        w = len(D[x] & D[y]) + sum(len(B[u] & D[y]) for u in D[x])
        correction = len(X[x] & X[y]) + sum(len(g[u] & X[y]) for u in X[x])
        assert w == 2*k-16 + (k-2)*((y in D[x])-(y in T[x])) + correction
        if y in T[x]:
            assert k-6 <= w <= k-4 and not D[x] & D[y]
            assert all(len(D[u] & D[y]) <= 1 for u in D[x])
            assert all(len(D[u] & D[x]) <= 1 for u in D[y])
        elif y not in B[x]:
            assert 2*k-16 <= w <= 2*k-8
    print("degree", k, "outer", len(vertices), "triple reconstruction and walk identity passed")
    return D, T


def trade(path):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == "40877e459d332aae0e2d57c083c76457d8ac297f92be404d5add3f4ba345bac0"
    g = {i: set() for i in range(243)}
    for line in data.splitlines():
        x, y = map(int, line.split())
        assert y not in g[x]
        g[x].add(y)
        g[y].add(x)
    D, T = paths(g, 0)
    x, y = 69, 172
    assert y not in g[x] and not D[x] & D[y]
    assert sum(len(D[u] & D[y]) for u in D[x]) == 18
    assert sum(len(T[u] & D[y]) for u in D[x]) == 10
    print("nonedge 69,172 has walk counts 18 and 10")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    scalar_bounds()
    lines()
    rook = {i: {j for j in range(9) if (i//3 == j//3) != (i%3 == j%3)} for i in range(9)}
    paths(rook, 0)
    source = Path(__file__).resolve().parent.parent / "conway-99-rooted" / "check.py"
    _, ternary = run_path(str(source))["ternary_graph"]()
    paths(ternary, (0,)*5)
    if len(sys.argv) > 1:
        trade(Path(sys.argv[1]))

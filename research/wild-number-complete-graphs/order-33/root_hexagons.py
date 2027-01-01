"""Check the four-common-neighbours and full-support examples by cycle walks."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import re

V = range(34)
C = range(33)


def core():
    """A hexagon X and seven squares Q_j, plus four choices of a third colour."""

    def q(j, t):
        return 6 + 4 * j + t

    mats = []
    for col in range(6):
        row = [-1] * 34

        def pair(x, y):
            assert x != y and row[x] == row[y] == -1
            row[x], row[y] = y, x

        if col < 2:
            for i in range(col, 6, 2):
                pair(i, (i + 1) % 6)
            for j in range(7):
                for t in range(4):
                    u = t ^ (1 << col)
                    if t < u:
                        pair(q(j, t), q(j, u))
        else:
            r = col - 2
            if r == 3:
                for i in range(3):
                    pair(i, i + 3)
                for t in range(2):
                    pair(q(r, t), q(r, t ^ 3))
            else:
                end, touch = (
                    ((0, 2), (1, 3, 5, 4)),
                    ((0, 4), (5, 1, 3, 2)),
                    ((1, 5), (0, 4, 2, 3)),
                )[r]
                pair(*end)
                for t, i in enumerate(touch):
                    pair(i, q(r, t))
            for j in range(1, 4):
                for t in range(4):
                    pair(q((r + j) % 7, t), q((r - j) % 7, t))
        assert min(row) >= 0
        mats.append(row)
    for x in V:
        assert len({m[x] for m in mats}) == 6
    return mats


def example():
    """Decode the certificate once, without reducing any entry modulo 34."""
    src = Path(__file__).resolve().parent.parent / "WildRootHexagonExample.lean"
    packed = re.findall(r"^\s*\|\s*(\d+) => (0x[0-9a-f]+)$", src.read_text(), re.M)
    assert [int(c) for c, _ in packed] == list(C)
    rows = []
    for _, data in packed:
        bits = int(data, 16)
        assert bits < 1 << (6 * len(V))
        rows.append([(bits >> (6 * x)) & 63 for x in V])
    assert rows[:6] == core()
    return rows


def partition(a, b):
    result = []
    todo = set(V)
    while todo:
        now = min(todo)
        seen = set()
        while now not in seen:
            seen.add(now)
            now = (a if len(seen) % 2 else b)[now]
        assert now == min(todo) and len(seen) >= 4 and len(seen) % 2 == 0
        assert all(a[x] in seen and b[x] in seen for x in seen)
        result.append(seen)
        todo -= seen
    return result


def check_factorization(mats):
    assert len(mats) == 33
    for row in mats:
        assert sorted(row) == list(V)
        assert all(row[x] != x and row[row[x]] == x for x in V)
    for x in V:
        assert sorted(row[x] for row in mats) == sorted(set(V) - {x})


def check(mats):
    check_factorization(mats)
    T = {}
    S = 0
    for a, b in combinations(C, 2):
        f, g = mats[a], mats[b]
        cycles = partition(f, g)
        S += sum(len(u) == 4 for u in cycles)
        comm = {x for x in V if f[g[x]] == g[f[x]]}
        assert comm == set().union(*(u for u in cycles if len(u) == 4))
        if len(comm) == 28:
            T[a, b] = set(V) - comm
            assert T[a, b] in cycles
    assert T[0, 1] == set(range(6))
    assert len(T) == 9
    labels = [Counter() for _ in V]
    for z in V:
        for f in mats:
            for x in V:
                if x < f[x] and z not in (x, f[x]):
                    labels[z][tuple(sorted((f[z], x, f[x])))] += 1
        assert sum(labels[z].values()) == 528 and max(labels[z].values()) <= 3
    print("tight", len(T))
    root_counts = Counter()
    for z in V:
        N = [set() for _ in C]
        for (x, y), U in T.items():
            if z in U:
                N[x].add(y)
                N[y].add(x)
        e = sum(map(len, N)) // 2
        assert e <= 272
        root_counts[e] += 1
        m = len(labels[z])
        n2 = sum(v == 2 for v in labels[z].values())
        assert 2 * len(T) + 3 * m + n2 <= 2128 and 2 * S + 3 * m + n2 <= 8464
        for x in C:
            for y in N[x]:
                assert len(N[x] & N[y]) <= 4
        if z == 0:
            assert e == 9 and 1 in N[0] and N[0] & N[1] == {2, 3, 4, 5}
            for c in sorted(N[0] & N[1]):
                common = T[0, 1] & T[0, c] & T[1, c]
                print(
                    "colour",
                    c,
                    "mate of 0",
                    mats[c][0],
                    "common hexagon points",
                    sorted(common),
                )
            assert [mats[c][0] for c in (2, 3, 5)] == [2, 4, 3]
            assert mats[4][0] == 14 and mats[4][1] == 5
    assert sum(e * n for e, n in root_counts.items()) == 6 * len(T)
    print("histogram of root edge counts", dict(sorted(root_counts.items())))


def full_support():
    """Build the second example by walking the two cycles through 0."""
    mats = [
        [a if x == 33 else 33 if x == a else (2 * a - x) % 33 for x in V] for a in C
    ]
    for a, b in [(0, 3), (1, 22)]:
        change = next(u for u in partition(mats[a], mats[b]) if 0 in u)
        for x in change:
            mats[a][x], mats[b][x] = mats[b][x], mats[a][x]
    check_factorization(mats)
    z = 11
    records = {
        tuple(sorted((f[z], x, f[x])))
        for f in mats
        for x in V
        if x < f[x] and z not in (x, f[x])
    }
    assert len(records) == 528
    assert all(f[g[z]] != g[f[z]] for f, g in combinations(mats, 2))
    print("distinct triples at the switched root", len(records))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check(example())
    full_support()

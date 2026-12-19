"""Exhaust the local path tests on a rook graph and optionally Djematene's eight controls."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys
from zipfile import ZipFile


def check(name, n, edges):
    graph = [set() for _ in range(n)]
    for x, y in edges:
        assert 0 <= x < n and 0 <= y < n and x != y and y not in graph[x]
        graph[x].add(y)
        graph[y].add(x)
    k, = {len(row) for row in graph}
    assert 2 * (n - 1) == k * k
    common = [[a & b for b in graph] for a in graph]
    tip = {}
    nonedges = []
    for x, y in combinations(range(n), 2):
        if x in graph[y]:
            z, = common[x][y]
            tip[x, y] = tip[y, x] = z
        else:
            assert len(common[x][y]) == 2
            nonedges.append((x, y))

    H = 2 * k * k - 21 * k + 55
    tot5 = tot6 = paths = joint = joined = 0
    corners = doubles = missing = directions = 0
    flags = Counter()
    for x, y in nonedges:
        a, b = common[x][y]
        X, Y = graph[x] - {a, b}, graph[y] - {a, b}
        F = [(u, w) for u in X for w in graph[u] & Y]
        assert len(F) == 2*k - 6
        special = {tip[x, a], tip[x, b], tip[y, a], tip[y, b]}
        t = sum(u in special and w in special for u, w in F)
        directions += t
        q2 = opposite2 = 0
        for u, w in F:
            blocked = {a, b} & (graph[u] | graph[w])
            p = (u in special) + (w in special)
            h = int(p == 0 and tip[x, u] in graph[tip[y, w]])
            q2 += h
            other = sum(z in special for z in graph[u] & (Y - {w}))
            other += sum(v in special for v in graph[w] & (X - {u}))
            assert len(blocked) == p
            through = 0
            for v, z in F:
                if (u == v or w == z or v in graph[u] or z in graph[w]
                        or z in graph[u] or v in graph[w]):
                    continue
                through += 1
                joint += 2 - p
                joined += len(({a, b} - blocked) & (graph[v] | graph[z]))
            assert through == 2*k - 15 + 4*p + h + other
            opposite2 += through
        assert q2 % 2 == 0 and opposite2 == 2*(H-t) + q2
        missing += q2 // 2
        tot6 += opposite2 // 2

        for r in (a, b):
            pentagons = marked = six = 0
            for u, w in product(X - graph[r], Y - graph[r]):
                if u in graph[w]:
                    pentagons += 1
                    marked += tip[u, w] in graph[r]
                    c = (x, r, y, w, u)
                    marks = sum(c[(i+3) % 5] in graph[tip[c[i], c[(i+1) % 5]]]
                                for i in range(5))
                    assert marks <= 2
                    flags[marks] += 1
                else:
                    six += len(common[u][w] - graph[x] - graph[r] - graph[y])
            assert pentagons == 2*k - 8 and six == H - t + marked
            tot5 += pentagons
            paths += six
            corners += marked

    assert directions % 6 == 0 and flags[2] % 10 == 0
    P, D = directions // 6, flags[2] // 10
    assert corners == 2*missing == 2*(len(nonedges) - 3*P)
    assert tot5 == n*k*(k-2)*(k-4) and paths == 2*tot6
    assert tot6 % 3 == 0 and tot6 // 3 == n*k*(k-2)*(H-2)//12 + missing
    assert joint == (2*(2*k-15)*(2*k-8)+28)*len(nonedges) - 84*P - 4*D
    assert joined == (8*k-48)*len(nonedges) + 48*P + 8*D
    print(name, k, P, D, tot5//5, tot6//3, joint, joined)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    print("name k P D C5 C6 shared-P4 cross-edge")
    check("rook", 9, ((u, v) for u, v in combinations(range(9), 2)
                      if u // 3 == v // 3 or u % 3 == v % 3))
    if len(sys.argv) == 2:
        path = Path(sys.argv[1])
        assert sha256(path.read_bytes()).hexdigest() == (
            "4e22ba9c83d8f7741ec77e1d3899659e71c85f90a8a41ceb6e34df841b766105")
        with ZipFile(path) as archive:
            names = [name for name in archive.namelist() if name.endswith(".edges")]
            assert len(names) == 8
            for name in names:
                check(Path(name).stem, 243, (map(int, row.split())
                                             for row in archive.read(name).splitlines()))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Replay the forced words and simple finite fixtures of the layered-cut barrier."""
from collections import Counter, deque
from itertools import combinations


def add(g, a, b):
    assert a != b and b not in g[a]
    g[a].add(b)
    g[b].add(a)


def word(m):
    n = 3*m + 2
    g = [set() for _ in range(2*n)]
    for a in range(2*n - 1):
        add(g, a, a + 1)
    for j in range(1, m + 1):
        for i in (3*j, 3*j + 1):
            add(g, 2*i - 5, 2*i)
    return g


def cycles(g):
    counts = Counter()
    for root in range(len(g)):
        def dfs(path, seen):
            x = path[-1]
            if len(path) >= 3 and root in g[x] and path[1] < x:
                counts[len(path)] += 1
            for y in g[x] - seen:
                if y > root:
                    dfs(path + (y,), seen | {y})
        dfs((root,), {root})
    return counts


def component(g, root, allowed):
    out = {root}
    todo = [root]
    for v in todo:
        for u in g[v] & allowed - out:
            out.add(u)
            todo.append(u)
    return out


def girth(g, vertices):
    best = len(vertices) + 1
    for s in vertices:
        d, parent = {s: 0}, {s: -1}
        q = deque([s])
        while q:
            v = q.popleft()
            for u in g[v]:
                if u not in d:
                    d[u], parent[u] = d[v] + 1, v
                    q.append(u)
                elif parent[v] != u and parent[u] != v:
                    best = min(best, d[u] + d[v] + 1)
    return best


def match(sets):
    owner = {}
    def insert(u, seen):
        for v in sorted(sets[u] - seen):
            seen.add(v)
            if v not in owner or insert(owner[v], seen):
                owner[v] = u
                return True
        return False
    for i in range(len(sets)):
        assert insert(i, set())
    return {u: v for v, u in owner.items()}


def heawood():
    return [{i, (i + 1) % 7, (i + 3) % 7} for i in range(7)]


def tutte_coxeter():
    def partitions(xs):
        if not xs:
            yield ()
            return
        for j in range(1, len(xs)):
            for tail in partitions(xs[1:j] + xs[j+1:]):
                yield ((xs[0], xs[j]),) + tail
    points = list(combinations(range(6), 2))
    lines = list(partitions(tuple(range(6))))
    assert len(points) == len(lines) == 15
    return [{j for j, line in enumerate(lines) if p in line} for p in points]


def layered(sets, matching, n):
    s = len(sets)
    g = [set() for _ in range(2*s*n)]
    for i in range(n):
        for l, nbr in enumerate(sets):
            for r in nbr:
                v = (i + (matching[l] != r)) % n
                add(g, 2*(s*i + l)+1, 2*(s*v + r))
    return g


def lift_fixtures():
    runs = []
    for base, g0 in [(heawood(), 6), (tutte_coxeter(), 8)]:
        s = len(base)
        M = match(base)
        chain = []
        roots = []
        for r in [2, 3, 5, 9, 15, 22]:
            g = layered(base, M, r+1)
            root = 1
            amb = component(g, root, set(range(len(g))))
            shore = component(g, root, set(range(2*s*r)))
            assert len(shore) >= 2*r
            assert all(len(g[v]) == 3 for v in amb)
            assert girth(g, amb) >= g0
            cut_r = sum(u not in shore for v in shore if v % 2 == 0 for u in g[v])
            cut_l = sum(u not in shore for v in shore if v % 2 == 1 for u in g[v])
            root_blocks = {v//2 for v in shore if v < 2*s and v % 2}
            assert cut_l == cut_r == 2*len(root_blocks) <= 2*s
            assert not roots or roots[-1] <= root_blocks
            roots.append(root_blocks)
            for v in shore:
                i = v//(2*s)
                if v % 2:
                    mate = 2*(s*i + M[(v//2) % s])
                    assert mate in shore and mate in g[v]
                    assert all(u//(2*s) == i+1 for u in g[v] & shore if u != mate)
            spare = {int(v % 2) for v in amb}
            assert spare == {0, 1}
            chain.append((r, len(shore)//2, cut_r, girth(g, amb)))
        runs.append(chain)
    return runs


def main():
    ncycles = 0
    for m in range(10):
        g = word(m)
        assert all(1 <= len(nbr) <= 3 for nbr in g)
        assert sum(3 - len(g[i]) for i in range(0, len(g), 2)) == m+3
        assert sum(3 - len(g[i]) for i in range(1, len(g), 2)) == m+3
        for i in range(1, len(g), 2):
            assert i-1 in g[i]
            assert all(j//2 >= i//2+1 for j in g[i] if j != i-1)
        expected = {6: 3*m} if m else {}
        expected.update({6+4*r: 4*(m-r) for r in range(1, m)})
        c = cycles(g)
        assert c == expected, (m, c, expected)
        ncycles += sum(c.values())
    lifts = lift_fixtures()
    print(f"10 forced words, {ncycles} simple cycles; "
          f"{sum(map(len, lifts))} layered fixtures (r, blocks, per-color cut, girth): {lifts}")


if __name__ == "__main__":
    main()

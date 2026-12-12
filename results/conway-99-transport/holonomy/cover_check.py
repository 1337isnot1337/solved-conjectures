"""Small controls for fixed square directions, volume and triangle labels."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb

from check import hamming


def cycles(adj):
    lines, squares = set(), set()
    for x in adj:
        for y, z in combinations(adj[x], 2):
            if z in adj[y]:
                assert adj[y] & adj[z] == {x}
                lines.add(tuple(sorted((x, y, z))))
            else:
                w, = adj[y] & adj[z] - {x}
                if x == min(x, y, z, w):
                    squares.add((x, min(y, z), w, max(y, z)))
    return lines, squares


def returns(adj):
    lines, squares = cycles(adj)

    def third(x, y):
        z, = adj[x] & adj[y]
        return z

    def move(x, y, u):
        z = third(x, y)
        if u == y:
            return z
        if u == z:
            return x
        v, = adj[u] & adj[y] - {x}
        return v

    profiles = Counter()
    for s in squares:
        apex = [third(s[i], s[(i + 1) % 4]) for i in range(4)]
        p = sum(apex[i] in adj[apex[i + 2]] for i in range(2))
        single = [[y for y in adj[x] if y not in s and adj[y].intersection(s) == {x}]
                  for x in s]
        cubes = sum(all(a[i] in adj[a[i - 1]] for i in range(4))
                    for a in product(*single))
        fixed = 0
        for u in adj[s[0]]:
            v = u
            for x, y in zip(s, s[1:] + s[:1]):
                v = move(x, y, v)
            fixed += (v == u)
        assert fixed == cubes + 2 * p
        profiles[p, cubes, fixed] += 1

    for x in adj:
        dist = {x: 0}
        todo = [x]
        for y in todo:
            for z in adj[y]:
                if z not in dist:
                    dist[z] = dist[y] + 1
                    todo.append(z)
        assert len(dist) == len(adj)
        for y, i in dist.items():
            assert sum(dist[z] < i for z in adj[y]) >= i
            assert sum(dist[z] - i for z in adj[y]) <= len(adj[x]) - 3 * i
        assert len(adj) <= 3 ** (len(adj[x]) // 2)
    print(len(adj), "points,", len(lines), "lines, square profiles", sorted(profiles.items()))
    return lines, squares, profiles


def models():
    points = list(permutations(range(5), 2))

    def step(x, y):
        return x[1] == y[0] and x[0] != y[1]

    adj = {x: {y for y in points if step(x, y) or step(y, x)} for x in points}
    lines, squares, stats = returns(adj)

    def total(s):
        return sum(1 if step(x, y) else -1 for x, y in zip(s, s[1:] + s[:1]))

    assert all(abs(total(s)) == 3 for s in lines)
    assert all(total(s) % 4 == 0 for s in squares)
    print("arc graph, absolute square sums", Counter(abs(total(s)) for s in squares))
    assert all(p == 0 for p, c, f in stats)
    for n in (2, 3):
        _, adj, _ = hamming(n)
        lines, squares, stats = returns(adj)
        assert stats == {(2, 2 * n - 4, 2 * n): 3 ** n * comb(n, 2)}


def parity():
    # Group algebra basis cancellation for all four-tuples in S4.
    group = list(permutations(range(4)))
    inv = {p: tuple(p.index(i) for i in range(4)) for p in group}

    def even(p, q, r, s):
        return (p == q and r == s) or (p == r and q == s) or (p == s and q == r)

    counts = Counter()
    for a, b, c, d in product(group, repeat=4):
        if not even(a, b, inv[c], inv[d]) or not even(b, c, inv[d], inv[a]):
            continue
        for p, q in ((a, c), (b, d)):
            assert (p == inv[p]) == (q == inv[q])
            if p != inv[p]:
                assert q in (p, inv[p])
        counts[(a == inv[a], b == inv[b])] += 1
    print("two-diagonal controls in S4", sorted(counts.items()))


if __name__ == "__main__":
    assert __debug__
    parity()
    models()

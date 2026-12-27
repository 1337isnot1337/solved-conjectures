"""Finite checks for the fixed-side orientations in TWO-CUT.md."""
from collections import Counter
from itertools import combinations, product


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def edges(seq):
    return set(combinations(seq, 2))


def adj(E, i, j):
    return (min(i, j), max(i, j)) in E


def backward_chords(path):
    return {(x, y) if j == i + 1 else (y, x)
            for (i, x), (j, y) in combinations(enumerate(path), 2)}


def forward(U, V):
    return set(product(U, V))


def distances(n, arcs):
    d = [[0 if i == j else 1 if (i, j) in arcs else n + 1 for j in range(n)]
         for i in range(n)]
    for k, row in enumerate(d):
        for i in range(n):
            if d[i][k] > n:
                continue
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k] + row[j])
    return d


def score(d):
    n = len(d)
    bad = set()
    for x, y, z in combinations(range(n), 3):
        for u, v, w in ((x, y, z), (x, z, y), (y, x, z),
                        (y, z, x), (z, x, y), (z, y, x)):
            if d[u][w] < n and d[u][v] + d[v][w] == d[u][w]:
                bad.add((1 << x) | (1 << y) | (1 << z))
                break
    return max(mask.bit_count() for mask in range(1 << n)
               if all(mask & t != t for t in bad))


def evaluate(kind, i, m, E, arcs, roots, a, miss, counts):
    n = i + m
    arcs = {(x, y) for x, y in arcs if adj(E, x, y)}
    assert len(arcs) == len(E)
    assert {(min(x, y), max(x, y)) for x, y in arcs} == E
    d = distances(n, arcs)
    s = score(d)
    unreachable = sum(all(d[r][v] >= n for r in roots) for v in range(n))
    upper = a + (1 if kind == "next" else 2)
    assert a <= s <= upper and unreachable <= miss
    counts[kind] += 1
    counts[(kind, s - a)] += 1
    if unreachable == s - 2:
        counts[(kind, "boundary")] += 1


def local(i, m, counts):
    # M is indexed starting at its neighbour of q, which has rank i.
    n = i + m
    I = list(range(i))
    M = list(range(i, n))
    required = edges(I) | set(zip(M, M[1:]))
    for extra in subsets(sorted(edges(range(n)) - required)):
        E = required | set(extra)
        contacts = [x for x in I if any((x, y) in E for y in M)]
        if not contacts:
            continue
        counts["graphs"] += 1
        order = [contacts[0]] + [x for x in I if x != contacts[0]]
        start = backward_chords(M) | forward(M, I)
        for r in range(min(i, 2), i + 1):
            P, Q = order[:i-r+2], order[i-r+2:]
            arcs = start | backward_chords(P) | forward(P, Q) | edges(Q)
            evaluate("lower", i, m, E, arcs, [i], r, 0, counts)
        # Compute first entry without any internal arcs of I.
        f = distances(n, {(x, y) for x, y in start if adj(E, x, y)})[i]
        arcs = start | edges(sorted(I, key=lambda x: -f[x]))
        evaluate("next", i, m, E, arcs, [i], i + 1, i - 1, counts)
        for j in range(1, m + 1):
            Y, Z = M[:j], M[j:]
            R = Y + I
            if any(sum(adj(E, x, y) for x, y in combinations(T, 2)) == 2
                   for T in combinations(R, 3)):
                continue
            if j >= 2:
                arcs = edges(R) | forward(R, Z) | backward_chords(Z)
                evaluate("higher0", i, m, E, arcs, Y[:1], len(R), i, counts)
            if Z:
                v, rest = Z[0], Z[1:]
                seq = sorted(R, key=lambda x: not adj(E, x, v))
                arcs = edges(seq + [v]) | forward(R + [v], rest) | backward_chords(rest)
                evaluate("higher1", i, m, E, arcs, Y, len(R) + 1, i, counts)


def rotation_obstruction():
    p, q, c = 0, 1, 2
    X = [3, 4, 5]
    L = [6, 7, 8]
    S = [9, 10, 11]
    E = (forward([p, q, c], X) | forward(L, S)
         | {(p, q), (p, L[0]), (p, L[2]), (q, L[1]), (q, L[2])})
    V = set(range(12))
    N = {x: {v for v in V if adj(E, x, v)} for x in V}
    assert min(map(len, N.values())) == 3
    cycle = [p, L[0], S[0], L[1], q]
    assert all(len(N[v].intersection(cycle)) == 2 for v in cycle)
    cuts = []
    for removed in combinations(sorted(V), 2):
        rest = V.difference(removed)
        seen = {min(rest)}
        while True:
            extra = rest.intersection(set.union(*(N[v] for v in seen))) - seen
            if not extra:
                break
            seen |= extra
        if seen != rest:
            cuts.append(removed)
    assert cuts == [(p, q)]

    def check(path, rest):
        if not rest:
            i, j = sorted((path.index(p), path.index(q)))
            assert 0 < i and j < 11 and i + 1 < j
            mid = set(path[i+1:j])
            outside = V - mid - {p, q}
            assert any(N[x] & outside for x in mid)
            return 1
        return sum(check(path + [x], rest - {x}) for x in rest & N[path[-1]])

    count = sum(check([x], V - {x}) for x in V)
    assert count > 0
    print("Hamilton orders of the obstruction, reversals counted separately", count)


def main():
    counts = Counter()
    for n in range(2, 7):
        for i in range(1, n):
            local(i, n - i, counts)
    print("Fixed-side graphs", counts["graphs"])
    for kind in ("lower", "next", "higher0", "higher1"):
        print(kind, counts[kind], [counts[kind, j] for j in range(3)],
              "unreachable count equals score minus two", counts[kind, "boundary"])
    rotation_obstruction()


if __name__ == "__main__":
    main()

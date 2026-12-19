"""Integer checks for the corner count. Does not assume the zero test passes."""

from itertools import combinations, combinations_with_replacement, product

V = range(7)
PAIRS = tuple(combinations(V, 2))
TRIPLES = tuple(combinations_with_replacement(range(1, 5), 3))


def cost(a, b, marked):
    a, b = sorted((a, b))
    if a == 1:
        return (39, 33, 26, 26)[b - 1]
    if b == 2:
        return 22 if marked else 12
    return 13


def root(n):
    best = 0
    count = 0
    for edges in combinations(PAIRS, n):
        adj = [0] * 7
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        d = [a.bit_count() for a in adj]
        if d != sorted(d) or d[-1] > 4:
            continue
        triangles = []
        for i, j in edges:
            for k in range(j + 1, 7):
                if (adj[i] & adj[j]) >> k & 1:
                    triangles.append((i, j, k))
        if any(adj[i] & adj[j] & adj[k] for i, j, k in triangles):
            continue
        if any(len(set(x) & set(y)) == 1 for x, y in combinations(triangles, 2)):
            continue
        count += 1
        best = max(best, sum(cost(d[i], d[j], adj[i] & adj[j]) for i, j in edges))
    return count, best


def grid(p, q):
    for x in TRIPLES:
        if x.count(1) != p:
            continue
        for y in TRIPLES:
            if y.count(1) != q:
                continue
            yield sum(cost(a, b, False) for a, b in product(x, y))


def double(d):
    # The first shared row carries both marks, the other has degree d.
    return sum(cost(a, b, i == 0 and j < 2)
               for i, a in enumerate((2, d, 1))
               for j, b in enumerate((2, 2, 1)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    r = [root(n) for n in range(11)]
    print("labeled supports in sorted degree order", [t for t, _ in r])
    print("point maxima", [v for _, v in r])
    assert max(v for _, v in r) == 144
    g = {(p, q): min(grid(p, q)) for p, q in combinations_with_replacement(range(4), 2)
         if p + q >= 3}
    print("grid minima ignoring marks", g)
    print("two private lines, guaranteed double", [double(d) for d in range(2, 5)])
    print("two private lines, unrestricted", min(grid(1, 1)))
    assert min(g.values()) >= 234
    assert min(double(d) for d in range(2, 5)) == 234
    assert min(grid(1, 1)) == 195
    assert 234 * 60 <= 144 * 99 < 234 * 61

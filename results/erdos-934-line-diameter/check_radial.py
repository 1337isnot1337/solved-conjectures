"""Exact examples for the support and trace argument in RADIAL.md."""
from itertools import combinations, product

from check import bits, graph, line_check, union


def layers(adj, x, t):
    reached = layer = 1 << x
    paths = [0] * len(adj)
    paths[x] = 1
    for i in range(t):
        assert all(not (adj[y] & layer) for y in bits(layer))
        outside = union(adj[y] for y in bits(layer)) & ~reached
        for y in bits(outside):
            paths[y] = sum(paths[u] for u in bits(adj[y] & layer))
            if i < t - 1:
                assert paths[y] == 1
        reached |= outside
        layer = outside
    assert reached.bit_count() == len(adj)
    return layer, paths


def check(adj, t):
    n, d, k = len(adj), adj[0].bit_count(), t - 1
    assert all(row.bit_count() == d for row in adj)
    line_check(adj, t)
    w = sum((d - 1)**i for i in range(t))
    rows = [1 << x for x in range(n)]
    for _ in range(k):
        rows = [union(rows[u] for u in bits(row)) for row in adj]
    assert all(row.bit_count() == w for row in rows)
    traces = 0
    for x in range(n):
        last, paths = layers(adj, x, t)
        active = 0
        for y in bits(last):
            assert paths[y] + (adj[y] & last).bit_count() == d
            if adj[y] & last:
                assert 2 * paths[y] == d
                active |= 1 << y
        assert active.bit_count() == 2 * (n - 2*w)
        classes = {rows[z] for y in range(n) if rows[y] == rows[x]
                   for z in bits(adj[y])}
        for support in classes:
            assert not support & rows[x]
            assert (support | rows[x] | active).bit_count() == n
            for y in bits(active):
                assert ((adj[y] & active & support) ==
                        (0 if (support >> y) & 1 else (adj[y] & active)))
        for y in range(n):
            a = (rows[x] & adj[y]).bit_count()
            assert a == (rows[y] & adj[x]).bit_count()
            assert 2*a == (0 if rows[x] >> y & 1 else d if active >> y & 1 else 2*d)
            traces += a*a
        if k % 2:
            assert (rows[x] & adj[x]) == adj[x]
        else:
            assert rows[x] >> x & 1
    # Multiply the trace difference in (9) by 4 d^2 w^2.
    assert 4 * (n*w*d*d - traces) == 2*n*(n - 2*w)*d*d
    print(f"t={t} degree={d} vertices={n} distinct rows={len(set(rows))}")


def quadrangle(p):
    # Points and totally isotropic lines of the standard symplectic four-space.
    def point(a):
        r = pow(next(x for x in a if x), -1, p)
        return tuple(x*r % p for x in a)

    points = sorted({point(a) for a in product(range(p), repeat=4) if any(a)})
    index = {a: i for i, a in enumerate(points)}
    lines = set()
    for a, b in combinations(points, 2):
        if (a[0]*b[1] - a[1]*b[0] + a[2]*b[3] - a[3]*b[2]) % p:
            continue
        line = {index[b]}
        for r in range(p):
            line.add(index[point(tuple((x + r*y) % p for x, y in zip(a, b)))])
        lines.add(frozenset(line))
    assert len(points) == len(lines) == (p+1)*(p*p+1)
    return graph(2*len(points), ((u, i) for i, line in enumerate(lines, len(points))
                                for u in line))


if __name__ == "__main__":
    for t in range(4, 10):
        for n in (2*t, 2*t+1):
            check(graph(n, [(i, (i+1) % n) for i in range(n)]), t)
    for p in (2, 3, 5):
        check(quadrangle(p), 4)
    # The layer and trace identities also hold at t=3 in the odd graph.
    triples = list(map(set, combinations(range(7), 3)))
    check(graph(35, ((i, j) for i, j in combinations(range(35), 2)
                     if triples[i].isdisjoint(triples[j]))), 3)

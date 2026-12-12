"""Check the examples and reconstruction in SPLIT-PLANES.md, Python 3.10+."""
from check import bits, graph, line_check, pairs, union
from check_girth_six import plane


def split(adj, x, moved):
    assert 0 < moved < adj[x] and not (moved & ~adj[x])
    z = len(adj)
    edges = [(u, v) for u, v in pairs(adj)
             if x not in (u, v) or not (moved >> (u+v-x) & 1)]
    return graph(z+1, edges + [(x, z)] + [(y, z) for y in bits(moved)])


def verify(adj, d):
    w = d*d-d+1
    assert len(adj) == 2*w+1 and len(pairs(adj)) == d*w+1
    assert max(row.bit_count() for row in adj) == d
    line_check(adj, 3)
    rows = [union(adj[y] for y in bits(row)) for row in adj]
    for x, n in enumerate(adj):
        assert rows[x].bit_count() == 1 + sum(adj[y].bit_count()-1 for y in bits(n))
        assert all(not (adj[y] & rows[x]) for y in bits(rows[x]))
        for y in bits(n):
            assert not rows[x] & rows[y]
            assert all((rows[x] | rows[y]) >> v & 1 or not (m & ~(rows[x] | rows[y]))
                       for v, m in enumerate(adj))
    # Split point 0 into 0 and z. The old lines occupy the second half.
    z = 2*w
    all_lines = ((1 << w)-1) << w
    incident = (adj[0] | adj[z]) & all_lines
    assert incident.bit_count() == d
    assert rows[0] | rows[z] == ((1 << w)-1) | (1 << z) | incident
    for v in range(1, w):
        assert (adj[v] & incident).bit_count() == 1
    # Treat z as the vertex temporarily removed, even for a balanced split.
    a, b = 1, adj[z].bit_count()-1
    assert d-adj[0].bit_count() == b-1
    assert all(d-adj[line].bit_count() == a-1 for line in bits(incident))
    assert w == a + (adj[0].bit_count()-1+b)*(d-1)


def two_subdivisions(base):
    # Negative control. Subdivide the first edge and each different original edge.
    (x, y), *rest = pairs(base)
    one = split(base, x, 1 << y)
    for u, v in rest:
        two = split(one, u, 1 << v)
        try:
            line_check(two, 3)
        except AssertionError:
            continue
        raise AssertionError(("unexpected line diameter", (x, y), (u, v)))
    return len(rest)


if __name__ == "__main__":
    for p in (2, 3, 5, 7):
        base = plane(p)
        fixed, *others = bits(base[0])
        for subset in range(1, 1 << len(others)):
            moved = sum(1 << y for i, y in enumerate(others) if subset >> i & 1)
            assert not (moved >> fixed & 1)
            verify(split(base, 0, moved), p+1)
        print(f"q={p} splits={(1 << p)-1} failed double subdivisions={two_subdivisions(base)}",
              flush=True)

"""Finite checks for the grid construction. No external packages required."""

from itertools import combinations, product


def graph(t, m):
    """Return an ordinary graph, including all edges implementing lists."""
    base = range(t)
    red, blue, common = range(t, t + 3)
    colors = set(range(t + 3))
    palette = {i: ('palette', i) for i in colors}
    edges = list(combinations(palette.values(), 2))
    vertices = set(palette.values())

    def add(v, allowed, neighbors=()):
        assert v not in vertices
        vertices.add(v)
        edges.extend((v, palette[i]) for i in colors.difference(allowed))
        edges.extend((v, w) for w in neighbors)

    grid = [[('cell', i, x, y) for x, y in product(range(m), repeat=2)] for i in base]
    for i in base:
        for v in grid[i]:
            add(v, {i, red, blue, common})
    cross = [edge for left, right in combinations(grid, 2) for edge in product(left, right)]
    edges.extend(cross)

    add(('select', 0), base)
    add(('select', 1), base, [('select', 0)])
    for i in base:
        d, e = [j for j in base if j != i][:2]
        gate, block = ('gate', i), ('block', i)
        add(gate, {i, red}, [('select', 0), ('select', 1)])
        add(block, {red, blue}, grid[i])
        for a in range(m):
            nxt = (a + 1) % m
            row = [('cell', i, a, b) for b in range(m)]
            col = [('cell', i, b, a) for b in range(m)]
            add(('row', i, a), {i, d, e, red} if a == 0 else {i, d, e},
                [('row', i, nxt), *row, *([gate] if a == 0 else [])])
            add(('col', i, a), {red, blue, d, e}, [('col', i, nxt), *col, block])
    assert all(u != v and u in vertices and v in vertices for u, v in edges)
    assert len(set(frozenset(edge) for edge in edges)) == len(edges)
    return vertices, edges, cross


def witness(t, m, edge):
    """Colors before deleting the chosen edge, in its given orientation."""
    out = {('palette', i): i for i in range(t + 3)}
    chosen = {}
    for k, (_, i, row, col) in enumerate(edge):
        out['select', k] = i
        chosen[i] = (row, col, t + k)
    for i in range(t):
        d, e = sorted(set(range(t)) - {i})[:2]
        r, c, spare = chosen.get(i, (0, 0, t))
        out['gate', i] = t if i in chosen else i
        out['block', i] = t + 1 if spare == t else t
        for a, b in product(range(m), repeat=2):
            color = i
            if i in chosen and a == r:
                color = t + 2 if b == c else spare
            out['cell', i, a, b] = color
        for kind, pos, special in [('row', r, i if i in chosen else t),
                                   ('col', c, spare)]:
            out[kind, i, pos] = special
            for k in range(1, m):
                out[kind, i, (pos + k) % m] = d if k % 2 else e
    return out


def check(t, m):
    vertices, edges, cross = graph(t, m)
    assert len(vertices) == t*(m*m + 2*m + 3) + 5
    assert len(cross) == t*(t-1)*m**4//2
    for edge in cross:
        for orientation in [edge, edge[::-1]]:
            colors = witness(t, m, orientation)
            assert colors.keys() == vertices and set(colors.values()) == set(range(t+3))
            clashes = [(u, v) for u, v in edges if colors[u] == colors[v]]
            assert clashes == [edge], (edge, clashes)
    print(f't={t}, m={m}: {len(vertices)} vertices, {len(edges)} edges, '
          f'{len(cross)} cross edges, both orientations checked')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for parameters in [(3, 3), (4, 3), (5, 3), (5, 5)]:
        check(*parameters)

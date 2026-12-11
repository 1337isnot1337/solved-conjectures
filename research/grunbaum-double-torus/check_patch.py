"""Verify a punctured torus and its complete boundary behavior, using Python 3."""

from collections import Counter, defaultdict

# Coherently oriented triangles. The boundary goes 0, 3, 2, 1, 0.
PATCH = [
    (1, 0, 8), (4, 0, 3), (0, 6, 8), (9, 0, 4), (7, 3, 2),
    (10, 2, 1), (5, 3, 6), (10, 5, 2), (5, 6, 9), (9, 6, 0),
    (9, 7, 2), (10, 4, 5), (3, 7, 6), (10, 9, 4), (1, 8, 9),
    (4, 3, 5), (9, 8, 7), (6, 7, 8), (9, 2, 5), (1, 9, 10),
]
RIM = [(1, 0), (2, 1), (3, 2), (0, 3)]


def edge(a, b):
    return min(a, b), max(a, b)


def triangles(faces):
    return [tuple(edge(f[i], f[i - 1]) for i in range(3)) for f in faces]


def surface(faces, rim, euler):
    """Check the simplicial surface, including the entire link at each vertex."""
    darts = set()
    links = defaultdict(dict)
    assert len(set(map(frozenset, faces))) == len(faces)
    for f in faces:
        assert len(f) == len(set(f)) == 3
        for i, x in enumerate(f):
            a, b = f[i - 1], f[(i + 1) % 3]
            assert (x, b) not in darts
            darts.add((x, b))
            links[x][a] = b
    assert {(x, y) for x, y in darts if (y, x) not in darts} == set(rim)
    edges = {edge(a, b) for a, b in darts}
    reached = {next(iter(links))}
    for _ in links:
        reached |= {b for a, b in darts if a in reached}
    assert reached == set(links)
    for x, link in links.items():
        start = set(link) - set(link.values())
        boundary = x in {a for a, b in rim}
        assert len(start) == int(boundary)
        first = next(iter(start or link))
        seen = set()
        v = first
        while v in link and v not in seen:
            seen.add(v)
            v = link[v]
        assert seen == set(link)
        assert (v not in link) if boundary else (v == first)
    assert len(links) - len(edges) + len(faces) == euler
    return edges


def signatures(faces, rim):
    """Enumerate up to renaming by fixing the colors on one triangle."""
    cells = triangles(faces)
    ans = Counter()

    def visit(color, todo):
        while todo:
            tri = max(todo, key=lambda t: sum(e in color for e in t))
            missing = [e for e in tri if e not in color]
            used = [color[e] for e in tri if e in color]
            if len(set(used)) != len(used):
                return
            todo = todo - {tri}
            left = {1, 2, 3} - set(used)
            if len(missing) == 2:
                a, b = missing
                x, y = left
                visit({**color, a: x, b: y}, todo)
                visit({**color, a: y, b: x}, todo)
                return
            assert len(missing) <= 1
            if missing:
                color[missing[0]] = left.pop()
        rename = {}
        word = ''.join(str(rename.setdefault(color[edge(*e)], len(rename) + 1))
                       for e in rim)
        ans[word] += 1

    visit(dict(zip(cells[0], (1, 2, 3))), set(cells[1:]))
    return dict(sorted(ans.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep assertions enabled.')
    edges = surface(PATCH, RIM, -1)
    assert (0, 2) not in edges and (1, 3) not in edges
    counts = signatures(PATCH, RIM)
    assert set(counts) == {'1122', '1221'}
    print('Chordless punctured torus:', 11, len(edges), len(PATCH))
    print('Colorings modulo permutation:', counts)

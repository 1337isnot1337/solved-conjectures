"""Small examples of the hexagon construction and all palette transitions."""

from collections import Counter
from itertools import combinations, count, permutations, product


def rotate(walk, root):
    i = walk.index(root)
    return walk[i:] + walk[:i]


def add_pair(walk, v, a, b, va, vb):
    """Splice in v-a and v-b, with the specified subdivision lists."""
    w = rotate(walk, v)
    i, j = w.index(a), w.index(b)
    if i > j:
        i, j, va, vb = j, i, vb, va
    # The four attaching corners are v, v, w[i], w[j] in that order.
    return ([v] + vb + w[j:] + [v] + va + w[i:j+1]
            + vb[::-1] + w[:i+1] + va[::-1])


def example(r, extra):
    # Begin with the path 0-1-2-3-4 as spanning tree.
    fresh = count(5)
    w = [0, 1, 2, 3, 4, 3, 2, 1]
    for v in (1, 3):
        w = add_pair(w, v, v - 1, v + 1,
                     [next(fresh) for _ in range(r - 1)],
                     [next(fresh) for _ in range(r - 1)])
    for v, a in extra:
        w = add_pair(w, v, a, a, [], [next(fresh) for _ in range(r - 1)])
    w = rotate(w, 0)
    m = len(w) // 2
    length = 2*m + 4*r
    for i in range(6):
        a = [next(fresh) for _ in range(r - 1)]
        b = [next(fresh) for _ in range(r - 1 + (m if i else 0))]
        w += [0] + a + [0] + b + [0] + a[::-1] + [0] + b[::-1]
    assert len(w) == 6*length and w[::length] == [0]*6
    return w, length, next(fresh)


def perimeter(length):
    x, y = 0, -length
    for dx, dy in [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]:
        for _ in range(length):
            yield x, y
            x, y = x + dx, y + dy
    assert (x, y) == (0, -length)


def hex_norm(x, y):
    return max(abs(x), abs(y), abs(x+y))


def check_example(r, extra):
    w, length, size = example(r, extra)
    darts = set(zip(w, w[1:] + w[:1]))
    assert len(darts) == len(w) and all((v, u) in darts for u, v in darts)
    assert all((i, i+1) in darts for i in range(4))
    assert all((u, v) in darts for u, v in extra)
    expected = Counter(w)
    rim = list(perimeter(length))
    for (i, (x, y)), (j, (u, v)) in combinations(enumerate(rim), 2):
        d = hex_norm(x-u, y-v)
        if d < length:
            assert d == min(j-i, len(w)-j+i)
    # Mark the two perimeter neighbors of each corner with one color.
    # They must be distinct, pairwise nonadjacent vertices of the base graph.
    marked = {w[(i + j) % len(w)] for i in range(0, len(w), length) for j in (-1, 1)}
    assert len(marked) == 12 and all((u, v) not in darts for u, v in combinations(marked, 2))
    label = dict(zip(rim, w))
    # Every list on the next hexagon loses at most two distinct colors.
    for x, y in perimeter(length - 1):
        outer = {label[x + u, y + v] for u, v in perimeter(1) if (x + u, y + v) in label}
        assert len(outer) in (2, 3)
        if len(outer) == 3:
            assert 0 in outer and len(outer & marked) == 2
    for x, y in product(range(1-length, length), repeat=2):
        if hex_norm(x, y) < length:
            label[x, y] = size
            size += 1
    turns = [{} for _ in range(size)]
    faces = 0
    for x, y in product(range(-length, length), repeat=2):
        a, b, c, d = (x, y), (x+1, y), (x, y+1), (x+1, y+1)
        for f in ((a, b, c), (d, c, b)):
            if not all(pt in label for pt in f):
                continue
            t = [label[pt] for pt in f]
            assert len(set(t)) == 3
            for j, v in enumerate(t):
                assert t[j-1] not in turns[v]
                turns[v][t[j-1]] = t[(j+1) % 3]
            faces += 1
    assert faces == 6*length**2
    for v, link in enumerate(turns):
        assert len(link) % 6 == 0
        assert len(link) == (3*expected[v] - 6*(v == 0) if v in expected else 6)
        assert all(v in turns[u] for u in link)
        start = u = next(iter(link))
        seen = set()
        while u not in seen:
            seen.add(u)
            u = link[u]
        assert u == start and seen == set(link)
    genus = len(extra) + 2 + 6
    assert size - faces//2 == 2 - 2*genus
    print('Hexagon, side, genus, vertices, triangles:', length, genus, size, faces)


def check_palettes():
    def precompose(p, a, b):
        return tuple(p[(a*x+b) % 3] for x in range(3))

    cases = 0
    for p in permutations(range(4), 3):
        for i in range(3):
            q = list(p)
            x, y = (i+1) % 3, (i+2) % 3
            spare, = set(range(4)) - set(p)
            palettes = [p]
            for j, value in ((x, spare), (y, p[x])):
                q[j] = value
                palettes.append(tuple(q))
            palettes += [precompose(f, -1, 2*i) for f in palettes]
            for j, f in enumerate(palettes):
                assert precompose(f, -1, 2*i) == palettes[(j+3) % 6]
                for h in (f, palettes[(j+1) % 6]):
                    assert all(f[u] != h[v] for u, v in permutations(range(3), 2))
            cases += 1
    print('Palette and reflection cases:', cases)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep assertions enabled.')
    check_example(3, [(0, 2), (0, 3), (1, 3)])  # K4 plus a leaf
    check_example(5, [(0, 4)])                  # C5
    check_example(3, [(i, j) for i, j in combinations(range(5), 2) if j > i + 1])  # K5
    check_palettes()

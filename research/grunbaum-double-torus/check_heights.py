"""Exercise the height construction on an even genus-two triangulation."""

from collections import Counter, defaultdict
from itertools import product

from check_patch import edge


GRAY = (0, 1, 3, 2)


def test_group():
    for sign in (1, -1):
        for offset in range(12):
            if (offset % 2 == 0) != (sign == 1):
                continue
            values = {GRAY[(offset + sign * i) % 4] ^ GRAY[i % 4]
                      for i in range(12)}
            assert len(values) == 1


def pieces():
    """Triangles with local integral labels and real coordinates times six."""
    # Start with a 3 by 4 square torus and add a center in every square.
    # The horizontal generator acts on labels by negation and on t by 3 - t.
    def first(x, y, center=False):
        key = ('F', x % 3, y % 4, center)
        label = 0 if center else (-1) ** (x + y)
        return key, label, 9, (x == 3 and not center)

    for i, j in product(range(3), range(4)):
        z = first(i, j, True)
        rim = [first(i, j), first(i + 1, j),
               first(i + 1, j + 1), first(i, j + 1)]
        for s in range(4):
            if (i, j, s) != (0, 0, 0):
                yield rim[s], rim[(s + 1) % 4], z

    # Glue in a punctured triangular torus of opposite orientation.
    # Its horizontal generator adds 1 to the labels and -2 to t.
    common = {(0, 0): first(0, 0)[0], (1, 0): first(1, 0)[0],
              (0, 1): first(0, 0, True)[0]}

    def second(x, y):
        pos = x % 4, y % 3
        key = common.get(pos, ('T', *pos))
        return key, 1 + x - y, 9 - 4 * max(0, x - 1), False

    for i, j in product(range(4), range(3)):
        a, b = second(i, j), second(i + 1, j)
        c, d = second(i, j + 1), second(i + 1, j + 1)
        if i or j:
            yield a, c, b
        yield d, b, c


def check_surface(faces, colors):
    links = defaultdict(dict)
    assert len(set(map(frozenset, faces))) == len(faces)
    for f in faces:
        assert len(set(f)) == 3
        for j, v in enumerate(f):
            a, b = f[j - 1], f[j - 2]
            assert a not in links[v]
            links[v][a] = b
    assert len(links) - len(colors) + len(faces) == -2
    for link in links.values():
        assert link.keys() == set(link.values())
        first = next(iter(link))
        u = first
        for k in range(len(link)):
            u = link[u]
            if u == first:
                break
        assert k + 1 == len(link)
    # Connectivity is also checked by transport across all triangles below.


def monodromy(faces):
    opposite = defaultdict(list)
    for i, f in enumerate(faces):
        for j in range(3):
            a, b, c = f[j], f[j - 2], f[j - 1]
            opposite[edge(a, b)].append((i, c))
    todo = [(0, (0, 1, 2))]
    seen = set()
    while todo:
        item = todo.pop()
        if item in seen:
            continue
        seen.add(item)
        i, labels = item
        f = faces[i]
        fixed = dict(zip(f, labels))
        for j in range(3):
            a, b, c = f[j], f[j - 2], f[j - 1]
            for k, other in opposite[edge(a, b)]:
                if k != i:
                    colors = {a: fixed[a], b: fixed[b], other: fixed[c]}
                    todo.append((k, tuple(colors[v] for v in faces[k])))
    assert len(seen) == 6 * len(faces)


def check(k):
    assert k % 3 == 1
    vertices, colors, faces = {}, {}, []
    ties = set()
    for coarse in pieces():
        grid = {}
        for i in range(k + 1):
            for j in range(k + 1 - i):
                weights = (k - i - j, i, j)
                terms = [(w, *p) for w, p in zip(weights, coarse) if w]
                key = tuple(sorted((v, w) for w, v, *_ in terms))
                u = vertices.setdefault(key, len(vertices))
                label = sum(w * x for w, _, x, _, _ in terms) % 3
                # Work with height numerator t and denominator 6k.
                t = sum(w * a for w, _, _, a, _ in terms)
                den = 6 * k
                low = label + 3 * ((t - den * label) // (3 * den))
                delta = 2 * (t - den * low) - 3 * den
                if delta == 0:
                    ties.add(u)
                flip = all(high for _, _, _, _, high in terms)
                h = low + 3 if delta > 0 or (delta == 0 and flip) else low
                assert 2 * abs(t - den * h) <= 3 * den and h % 3 == label
                grid[i, j] = u, t, h

        def triangle(*positions):
            data = [grid[p] for p in positions]
            faces.append(tuple(u for u, _, _ in data))
            used = set()
            for idx, (u, t, h) in enumerate(data):
                v, r, l = data[idx - 1]
                assert abs(t - r) < 6 * k and abs(h - l) in (1, 2)
                color = GRAY[h % 4] ^ GRAY[l % 4]
                assert colors.setdefault(edge(u, v), color) == color
                used.add(color)
            assert used == {1, 2, 3}

        for i in range(k):
            for j in range(k - i):
                triangle((i, j), (i + 1, j), (i, j + 1))
                if i + j + 2 <= k:
                    triangle((i + 1, j + 1), (i, j + 1), (i + 1, j))
    check_surface(faces, colors)
    degree = Counter(v for e in colors for v in e)
    assert all(d % 2 == 0 for d in degree.values())
    assert len(faces) == 70 * k * k and ties
    monodromy(faces)
    print(k, len(vertices), len(colors), len(faces), len(ties))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep assertions enabled.')
    test_group()
    print('scale vertices edges triangles tie_vertices')
    for scale in (1, 4, 16):
        check(scale)

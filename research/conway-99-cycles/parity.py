"""Check the two path matchings, holonomies and crossing parities in PARITY.md."""
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import sys
from zipfile import ZipFile


def cycles(p):
    assert sorted(p) == list(range(len(p)))
    seen = set()
    count = 0
    for i in range(len(p)):
        if i not in seen:
            count += 1
            while i not in seen:
                seen.add(i)
                i = p[i]
    return count


def parity(p):
    return (len(p) - cycles(p)) % 2


def minors(left, rows):
    # Product over F_2. The right factor is symmetric.
    size = range(len(rows))
    b = [sum(((x & y).bit_count() % 2) << j for j, y in enumerate(rows)) for x in left]
    diagonal = sum(b[i] >> i & 1 for i in size)
    mixed = sum(b[i] >> j & b[j] >> i & 1 for i, j in combinations(size, 2))
    return (comb(diagonal, 2) + mixed) % 2


def check(name, n, edges):
    rng = Random(14)
    vertices = range(n)
    label = list(vertices)
    rng.shuffle(label)
    g = [set() for _ in vertices]
    for a, b in edges:
        assert 0 <= a < n and 0 <= b < n and a != b
        x, y = label[a], label[b]
        assert y not in g[x]
        g[x].add(y)
        g[y].add(x)
    k, = {len(v) for v in g}
    tip, middle, directed, triangles = {}, {}, set(), []
    for x, y in combinations(vertices, 2):
        if x in g[y]:
            c, = g[x] & g[y]
            tip[x, y] = tip[y, x] = c
            if c > y:
                i, j = (y, c) if rng.randrange(2) else (c, y)
                triangles.append((x, i, j))
                directed.update(((x, i), (i, j), (j, x)))
        else:
            a, b = sorted(g[x] & g[y])
            middle[x, y] = middle[y, x] = a, b

    paths = [(x, y, z) for x in vertices for z in vertices if (x, z) in middle
             for y in middle[x, z]]
    positive = [p for p in paths if p[1:] in directed]
    position = {v: i for i, v in enumerate(paths)}

    def mate(x, y, z):
        return x, y, tip[y, z]

    def square(x, y, z):
        a, b = middle[x, z]
        return (b if y == a else a), z, y

    def matching(f):
        return parity([position[q] for v in positive for q in (v, f(*v))])

    r, s = matching(mate), matching(square)
    order = {v: i for i, v in enumerate(positive)}
    product = parity([order[mate(*square(*v))] for v in positive])

    def step(u, x, y):
        v, = (g[u] & g[y]) - {x}
        return v

    negative = total = 0
    for x, y, z in triangles:
        fiber = sorted(g[x] - {y, z})
        p = [fiber.index(step(step(step(u, x, y), y, z), z, x)) for u in fiber]
        h = cycles(p)
        total += h
        negative += (len(p) - h) % 2

    m = n*k//2
    squares = len(middle)//4
    increasing = sum(i < a < j < b for (i, j), (a, b) in middle.items())
    crossings = sum(sum(v < i for v in g[j])*sum(v > j for v in g[i])
                    for i, j in combinations(vertices, 2))
    rows = [sum(1 << j for j in v) for v in g]
    lower = [(1 << i) - 1 for i in vertices]
    upper = [v & ~x for v, x in zip(rows, lower)]
    assert minors(lower, rows) == (crossings + comb(m, 2)) % 2
    assert minors(upper, rows) == (increasing + comb(m, 2)) % 2
    assert r == (squares + crossings) % 2 and s == (squares + increasing) % 2
    assert r ^ s == product == negative % 2 == total % 2 == 0
    print(name, "negative", negative, "cycles", total, "matching parities", r, s)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check("rook", 9, ((a, b) for a, b in combinations(range(9), 2)
                      if a // 3 == b // 3 or a % 3 == b % 3))
    if len(sys.argv) == 2:
        path = Path(sys.argv[1])
        assert sha256(path.read_bytes()).hexdigest() == (
            "4e22ba9c83d8f7741ec77e1d3899659e71c85f90a8a41ceb6e34df841b766105")
        with ZipFile(path) as archive:
            names = [name for name in archive.namelist() if name.endswith(".edges")]
            assert len(names) == 8
            for name in names:
                check(Path(name).stem, 243, (map(int, row.split())
                                             for row in archive.read(name).splitlines()))

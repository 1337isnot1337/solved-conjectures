"""Enumerate the 29-site charts for two agreements on one line."""

from collections import Counter
from itertools import combinations, permutations, product
import sys

n = 29
indices = range(n)


def bits(s):
    return sum(1 << i for i in s)


def sites(x):
    return tuple(i for i in indices if x >> i & 1)


# Base, H, E, J, K in order. The three listed triples are parallel lines.
panels = [
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]],
    [[0, 1, 2], [9, 11, 13], [10, 12, 14]],
    [[3, 4, 5], [15, 17, 19], [16, 18, 20]],
    [[0, 3, 6], [9, 21, 23], [10, 22, 24]],
    [[1, 4, 7], [11, 25, 27], [12, 26, 28]],
]
sets = [set(sum(x, [])) for x in panels]
masks = list(map(bits, sets))
base = [0] * n
for panel in panels:
    for line in panel + list(zip(*panel)):
        for i in line:
            for j in line:
                if j != i:
                    base[i] |= 1 << j


def good(a):
    for j in indices:
        for i in range(j):
            if (a[i] & a[j]).bit_count() + ((a[j] >> i) & 1) > 2:
                return False
        for k, s in enumerate(sets):
            if (a[j] & masks[k]).bit_count() > (4 if j in s else 1):
                return False
    return True


def unmatched(a, i, j):
    xs = tuple(v for v in sets[i] - sets[j] if not a[v] & masks[j])
    ys = tuple(v for v in sets[j] - sets[i] if not a[v] & masks[i])
    assert len(xs) == len(ys)
    return xs, ys


# Match outstanding contacts J-K, E-J, E-K, H-E in that order.
# Every other contact between panels was forced by the initial edges.
def generate(a, pairs=((3, 4), (2, 3), (2, 4), (1, 2))):
    if not pairs:
        assert all(not unmatched(a, i, j)[0] for i, j in combinations(range(5), 2))
        yield tuple(a)
        return
    xs, ys = unmatched(a, *pairs[0])
    for order in permutations(ys):
        b = a.copy()
        for x, y in zip(xs, order):
            b[x] |= 1 << y
            b[y] |= 1 << x
        if good(b):
            yield from generate(b, pairs[1:])


# The column interchange and the independent layer flips on the two row
# extensions produce exactly eight allowed renamings of this labeled chart.
def swaps(*pairs):
    r = list(indices)
    for a, b in pairs:
        r[a] = b
        r[b] = a
    return r


def action():
    generators = [
        swaps(
            (0, 1),
            (3, 4),
            (6, 7),
            (9, 11),
            (10, 12),
            (15, 17),
            (16, 18),
            (21, 25),
            (22, 26),
            (23, 27),
            (24, 28),
        ),
        swaps((9, 10), (11, 12), (13, 14), (21, 22), (23, 24), (25, 26), (27, 28)),
        swaps((15, 16), (17, 18), (19, 20)),
    ]
    for flags in product((0, 1), repeat=3):
        r = list(indices)
        for f, g in zip(flags, generators):
            if f:
                r = [g[x] for x in r]
        yield r


def relabel(a, r):
    b = [0] * n
    for i, m in enumerate(a):
        b[r[i]] = bits(r[j] for j in sites(m))
    return tuple(b)


# A trace has one vertex in each panel. Identical choices in two
# overlapping extensions refer to the same vertex.
def choices(a):
    uncovered = Counter()
    need = {}
    for i, j in combinations(indices, 2):
        need[i, j] = 2 - ((a[i] >> j) & 1) - (a[i] & a[j]).bit_count()
    for i in range(9):
        sub = [s - sets[0] for s in sets[1:] if i not in s]
        for selection in product(*sub):
            c = frozenset((i, *selection))
            if any(len(c & s) != 1 for s in sets):
                continue
            code = bits(c)
            if any(need[t] == 0 for t in combinations(sorted(c), 2)):
                continue
            if any((a[v] & code).bit_count() + (v in c) > 2 for v in indices):
                continue
            assert not uncovered[code]
            uncovered[code] = need[tuple(sorted(c))] if len(c) == 2 else 1
    support = Counter()
    for code, v in uncovered.items():
        support.update({z: v for z in combinations(sites(code), 2)})
    return (
        list(sorted(uncovered.elements()))
        if all(support[k] >= v for k, v in need.items())
        else []
    )


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    full = set(generate(base))
    counts = Counter()
    emitted = 0
    print("labeled", len(full), file=sys.stderr)
    assert len(full) == 2686
    while full:
        a = min(full)
        images = {relabel(a, r) for r in action()}
        assert images <= full
        full.difference_update(images)
        counts[len(images)] += 1
        t = choices(a)
        if t:
            print(*a, len(t), *t)
            emitted += 1
    print("orbit sizes", sorted(counts.items()), file=sys.stderr)
    print("orbits", sum(counts.values()), "supported", emitted, file=sys.stderr)
    assert sum(counts.values()) == 393
    assert emitted == 339


if __name__ == "__main__":
    main()

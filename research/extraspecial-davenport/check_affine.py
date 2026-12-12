"""Independent finite consistency checks for the signed-fiber argument. Python 3."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb


def omega(v, w):
    return sum(v[i] * w[i+1] - v[i+1] * w[i] for i in range(0, len(v), 2)) % 3


def add(*vectors):
    return tuple(sum(c) % 3 for c in zip(*vectors))


def neg(v):
    return tuple(-x % 3 for x in v)


def balanced(a, b, c):
    return omega(a, b) == omega(b, c) == omega(c, a) != 0


def check_profiles():
    # These are all possible restrictions to three pairwise nonorthogonal
    # corners. With at least two corners present, both are nonisolated.
    patterns = [a for a in product(range(3), repeat=3)
                if a.count(0) >= 2 or 2 not in a]
    t = (1, 1, 1)
    matches = [(a, b) for a in patterns for b in patterns
               if add(t, a, b) == (0, 0, 0)]
    assert matches == [(t, t)]
    print(len(patterns)**2, 'ordered profile restrictions checked')


def check_triangles():
    space = set(product(range(3), repeat=4))
    zero = (0,)*4
    space.remove(zero)
    inner = {x: {y: omega(x, y) for y in space} for x in space}
    counts = Counter()
    swaps = Counter()
    for a, b, c in combinations(sorted(space), 3):
        if not balanced(a, b, c):
            continue
        h = add(a, b, c)
        dep = h == zero
        counts[dep] += 1
        T = (a, b, c)
        iso = {x for x in space if not any(inner[v][x] for v in T)}
        assert not set(T) & iso
        if dep:
            assert len(iso) == 8
        else:
            assert iso == {h, neg(h)}
        for l in space - iso:
            # Slot i means that the other two corners are present.
            slots = []
            for i in range(3):
                j, k = T[(i+1)%3], T[(i+2)%3]
                d, e = inner[k][l], inner[l][j]
                if (d == e == 0) or (d == e == inner[j][k]):
                    slots.append(i)
                    if d:
                        if inner[T[i]][l]:
                            assert all(inner[z][l] for z in T)
                            assert not dep and all(inner[z][l] for z in iso)
                            swaps['crossing'] += 1
                        elif not dep:
                            assert add(l, neg(T[i])) in {zero, h, neg(h)}
            assert len(slots) <= 1
    assert counts == {True: 720, False: 5760}
    print(counts[True], 'dependent and', counts[False], 'independent triples,',
          swaps['crossing'], 'crossing replacements')


def signed_sums(vectors):
    zero = (0, 0)
    result = Counter()
    for bits in product((0, 1), repeat=len(vectors)):
        total = add(zero, *(v for v, take in zip(vectors, bits) if take))
        result[total] += (-1)**sum(bits)
    return result


def check_fibers():
    space = list(product(range(3), repeat=2))
    tested = 0
    for n in range(2, 6):
        for vectors in combinations_with_replacement(space, n):
            values = signed_sums(vectors)
            if n == 5:
                assert all(x % 3 == 0 for x in values.values())
            if n == 4:
                assert len({values[y] % 3 for y in space}) == 1
            if n == 3:
                c = values[0, 0]
                assert all((values[a, b] - c - a*(values[1, 0]-c)
                            - b*(values[0, 1]-c)) % 3 == 0 for a, b in space)
            if n == 2:
                # Interpolate on the full ternary plane. The coefficient
                # extraction rows correspond to degrees zero, one and two.
                rows = ((1, 0, 0), (0, 2, 1), (2, 2, 2))
                for i, j in ((1, 2), (2, 1), (2, 2)):
                    assert sum(rows[i][a]*rows[j][b]*values[a, b]
                               for a, b in space) % 3 == 0
            tested += 1
    assert tested == sum(comb(n+8, n) for n in range(2, 6))
    print(tested, 'signed subset-sum tables in dimension two')


if __name__ == '__main__':
    check_profiles()
    check_fibers()
    check_triangles()

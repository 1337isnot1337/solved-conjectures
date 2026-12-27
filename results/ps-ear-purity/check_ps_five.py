"""Verify the ten-vertex obstruction and its small-dimensional family in Python 3.10+."""

from itertools import combinations, product
from math import comb


def require(ok, where):
    if not ok:
        raise ValueError(where)


def h_vector(d):
    # Label a=0, B={1,2,3}, C={4,5,6}, D={7,...,d+3}.
    vertices = set(range(d + 4))
    b, c, big = {1, 2, 3}, {4, 5, 6}, vertices - set(range(7))
    k = {7, 8, 9}
    q = vertices - {0, 1, 4} - k
    f = vertices - {0, 1, 4, 2, 7}
    pieces = ((set(), (b, c, big)), ({0}, (k, q)), ({0, 1}, (f,)))
    for i, (core, blocks) in enumerate(pieces):
        require(len(core) + sum(len(s) - 1 for s in blocks) == d, (i, 'rank'))
        require(len(set.union(core, *blocks)) == len(core) + sum(map(len, blocks)), (i, 'overlap'))

    counts = [0] * (d + 1)
    for size in range(len(vertices) + 1):
        for subset in combinations(vertices, size):
            face = set(subset)
            old = False
            for i, (core, blocks) in enumerate(pieces):
                inside = face <= set.union(core, *blocks) and all(not s <= face for s in blocks)
                if inside and i:
                    require(old == (not core <= face), (i, subset))
                old = old or inside
            if old:
                counts[size] += 1

    h = tuple(sum((-1)**(j-i) * comb(d-i, j-i) * counts[i] for i in range(j+1))
              for j in range(d+1))
    print('Degree', d, 'face counts', counts, 'h-vector', h)
    require(h[:3] == (1, 4, 9) and h[-3:] == (10, 6, 3), h)
    require(h[3] == h[-4] == (11 if d == 6 else 12), h)
    return h


def exhaust_six(h):
    # A bit represents a monomial at a fixed degree. Use the same coding for every top.
    require(h == (1, 4, 9, 11, 10, 6, 3), h)
    bits = [{} for _ in h]
    boxes = []
    for top in product(range(7), repeat=4):
        if sum(top) != 6:
            continue
        layers = [0] * 7
        for divisor in product(*(range(i + 1) for i in top)):
            j = sum(divisor)
            index = bits[j].setdefault(divisor, len(bits[j]))
            layers[j] |= 1 << index
        boxes.append(layers)
    require(len(boxes) == 84 and [len(b) for b in bits] == [comb(j+3, 3) for j in range(7)], bits)
    order = (1, 5, 4, 2, 3, 6, 0)
    counts = [0] * (len(order) + 1)
    for a, b, c in combinations(boxes, 3):
        counts[0] += 1
        for i, j in enumerate(order, 1):
            if (a[j] | b[j] | c[j]).bit_count() != h[j]:
                break
            counts[i] += 1
        else:
            raise ValueError('Pure realization found')
    print('Degrees tested', order, 'successive survivors', counts)
    require(counts[0] == comb(84, 3) and counts[-1] == 0, counts)


if __name__ == '__main__':
    exhaust_six(h_vector(6))
    for degree in range(7, 11):
        h_vector(degree)

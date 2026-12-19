"""Check the local formulas for the Erdős 600 construction.

Run with Python 3.10 or later. The small instances exercise the exceptions
and the intersections. The large-parameter proof is in CODEGREE.md.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from random import Random


def verify_lift(k, b):
    rng = Random(600000 + 100*k + b)
    masks = [sum(1 << i for i in s) for s in combinations(range(3*k), k)]
    L = len(masks)
    D = comb(2*k, k)
    # Two base triangles meeting in one base vertex. That fiber has
    # a different inactive vertex for the two blocks.
    blocks = ((0, 1, 2), (0, 3, 4))
    sizes = [b*L + int(i in (0, 1, 4)) for i in range(5)]
    fibers = [list(range(sum(sizes[:i]), sum(sizes[:i+1]))) for i in range(5)]
    rows = [0]*sum(sizes)
    degree = Counter()
    expect = defaultdict(int)
    block_count = 0
    for idx, block in enumerate(blocks):
        labels = {}
        local = {}
        for i in block:
            pool = masks*b
            rng.shuffle(pool)
            active = list(fibers[i])
            if sizes[i] > b*L:
                active.pop(idx)
            local[i] = active
            labels.update(zip(active, pool))
            for x in active:
                degree[x] += 2*b*D
        for i, j in combinations(block, 2):
            for x in local[i]:
                for y in local[j]:
                    t = (labels[x] & labels[y]).bit_count()
                    if t == 0:
                        rows[x] |= 1 << y
                        rows[y] |= 1 << x
                    expect[x, y] = b*comb(k+t, k)
                    block_count += 1
        for i in block:
            for x, y in combinations(local[i], 2):
                t = (labels[x] & labels[y]).bit_count()
                expect[x, y] += 2*b*comb(k+t, k)
    assert all(row.bit_count() == degree[i] for i, row in enumerate(rows))
    assert sum(row.bit_count() for row in rows) == 12*b*b*L*D
    which = {x: i for i, verts in enumerate(fibers) for x in verts}
    ext = Counter()
    for x, y in combinations(range(sum(sizes)), 2):
        codeg = (rows[x] & rows[y]).bit_count()
        if (rows[x] >> y) & 1:
            assert codeg == b
        if which[x] in (1, 2) and which[y] in (3, 4):
            # In these small examples the union bound need not apply.
            assert codeg == sum((rows[x] >> z) & (rows[y] >> z) & 1
                                for z in fibers[0])
            ext[codeg] += 1
        else:
            assert codeg == expect[x, y]
    print("k", k, "b", b, "vertices", len(rows), "pairs", comb(len(rows), 2),
          "block tests", block_count, "cross pairs", sum(ext.values()),
          "cross range", (min(ext), max(ext)))


def verify_tail():
    # For the worst alignment of the active sets the overlap test samples
    # D0 elements against a target of size D0-1 in a universe of size L0.
    for k in range(2, 5):
        for b in (1, 2, 3):
            L0 = b*comb(3*k, k)
            D0 = b*comb(2*k, k)
            num = sum(comb(D0-1, j)*comb(L0-D0+1, D0-j)
                      for j in range(k+1))
            assert (num*L0**D0
                    <= comb(L0, D0)*comb(D0, k)*(L0-D0+1+k)**D0)
    # For n <= exp(k^2) and b=1, log D <= 2k. This comparison
    # checks a strict negative log bound at selected k without floats.
    for k in (24, 48, 96, 192):
        L = comb(3*k, k)
        D = comb(2*k, k)
        assert D*(D-1-k) > 5*k*k*L
    print("nine hypergeometric comparisons and four union bounds passed")


def verify_base():
    for m in (256, 257):
        S = (0, 1, 32 + int(m % 2 == 1), 34, 39, 40)
        assert all(a == b == c for a in S for b in S for c in S
                   if (a + b - 2*c) % m == 0)
        assert len({2*s % m for s in S}) == len(S)
        assert m//2 not in {(a+b) % m for a in S for b in S}
        assert m//2 not in {(2*a-b) % m for a in S for b in S}
    print("even and odd base checks passed")


if __name__ == "__main__":
    for size in (2, 3):
        for mult in (1, 2):
            verify_lift(size, mult)
    verify_tail()
    verify_base()

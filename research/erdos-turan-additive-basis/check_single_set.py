"""Finite controls for the fixed-radix proof. Use colex ranks as one
concrete choice of label ordering. Lean works with Finset.equivFin.
"""

from collections import Counter
from itertools import combinations, product
from math import comb

Q, R = 2**24, 2**19


def spread(m, x):
    out, power = 0, 1
    while x:
        x, d = divmod(x, m)
        out += power * d
        power *= Q
    return out


def reflect(h, x):
    center = 0
    for i in reversed(range(h)):
        digit = (x // Q**i) % Q
        center = Q * center + R * (digit // R) + R - 1
    return center


def payload(x):
    while x:
        x, d = divmod(x, Q)
        if d >= R:
            return False
    return True


def block(points):
    points = sorted(points)
    h = len(points)
    assert len(set(points)) == h and points[-1] < Q**h
    assert all(payload(x) for x in points)
    assert all(b-a < c-b for a, b, c in combinations(points, 3))
    rank = sum(comb(x, i+1) for i, x in enumerate(points))
    assert rank < comb(Q**h, h)
    label = Q**(h*h) + rank
    tag = 2*R * (spread(2, label) + 3*spread(2, label*label))
    assert tag + points[-1] < 2**(1152*h*h + 72)
    return tag, [tag + x for x in points]


def cap_check():
    pool = set()
    digits = [0, 1, 2, 3, 4, 7, R-2, R-1, Q, Q+1, Q*(R-1)+R-1]
    for h in (1, 2, 3):
        for points in combinations(digits, h):
            if points[-1] >= Q**h or not all(map(payload, points)):
                continue
            if any(b-a >= c-b for a, b, c in combinations(points, 3)):
                continue
            _, pts = block(points)
            assert pool.isdisjoint(pts)
            pool.update(pts)
    counts = Counter(x+y for x, y in product(pool, repeat=2))
    assert max(counts.values()) == 4
    print("Ordered self cap 4 on", len(pool), "sample points")


def affine_check():
    # A thin basis is the union of the sets with only even or only odd
    # binary positions. These operands all have only even positions.
    h, q, b, r = 6, 4, 7, 1
    y = [sum(4**j for j in range(h)) - 4**i for i in reversed(range(h))]
    centers = {reflect(h, x) for x in y}
    assert len(centers) == 1
    c = centers.pop()
    tag, pts = block(c-x for x in y)
    operands = [q*x+r for x in y]
    assert all(all((x >> i) & 1 == 0 for i in range(1, x.bit_length(), 2)) for x in operands)
    target = q*(tag+c) + b + r
    assert target < 2**(1152*h*h + h + 73)
    assert sum(q*d+b+x == target for d in pts for x in operands) == h
    print("Six mixed representations for multiplier 4 and offset 7")


if __name__ == "__main__":
    assert 24 * 25**24 < 64 * 24**24
    for h in range(1, 65):
        assert sum(comb(24*h, j) for j in range(h)) < 64**h
    extremes = (0, 1, R-1, R, R+1, Q-R, Q-1)
    for digits in product(extremes, repeat=4):
        x = sum(d*Q**i for i, d in enumerate(digits))
        c = reflect(4, x)
        assert x <= c < Q**4 and payload(c-x)
    cap_check()
    affine_check()

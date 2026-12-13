"""Finite cross-checks for the growing-facets proof. Standard library only."""

from fractions import Fraction
from itertools import product
from math import comb


def check_arc(q, polynomial):
    """Check each affine line by listing its points. Infinity has no arc points."""
    field = range(q)

    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= polynomial
        return z

    assert all(len({mul(x, y) for y in field}) == q for x in range(1, q))
    # An irreducible X^2 + X + a gives the norm of x+yX.
    a = next(iter(set(field) - {mul(x, x) ^ x for x in field}))
    lines = [[(x, mul(x, s) ^ c) for x in field] for s, c in product(field, repeat=2)]
    lines.extend([[(c, y) for y in field] for c in field])
    for j in range(1, q.bit_length()):
        t = 1 << j
        arc = {(x, y) for x, y in product(field, repeat=2)
               if mul(x, x) ^ mul(x, y) ^ mul(a, mul(y, y)) < t}
        assert len(arc) == (t - 1) * q + t
        assert all(sum(p in arc for p in line) in (0, t) for line in lines)
    return len(lines) * (q.bit_length() - 1)


def partitions(n, maximum):
    if n == 0:
        yield ()
    for part in range(1, min(n, maximum) + 1):
        for tail in partitions(n - part, part):
            yield (part,) + tail


def check_parent(r, t, h, d):
    """Enumerate even unrealizable zero patterns on each color multiset.

    Put all last slots first. A coordinate on a two-dimensional kernel
    vanishes on one of the t marked directions, an unmarked direction (t),
    or everywhere (t+1). In the last case deleting it cannot leave rank r-1.
    Count valid vertex deletions with their full color multiplicities.
    """
    best = cases = 0
    for sizes in partitions(r + 1, r + 1):
        if r - len(sizes) > d:
            continue
        for labels in product(range(t + 2), repeat=r + 1):
            cases += 1
            count = 0
            for i, size in enumerate(sizes):
                if r - len(sizes) + (size == 1) > d or labels[i] >= t:
                    continue
                if labels.count(labels[i]) - 1 + labels.count(t + 1) <= h - 1:
                    count += size
            best = max(best, count)
    assert best <= t * h + d + 1
    return cases, best


def check_projection():
    """For r=q=m=t=2 list all M,L on two slots and their two extensions."""
    # M is a row of four bits. An L column encodes three bits as an integer.
    # At t=q the arc is the whole affine chart with low bit 1.
    hits = [0, 0]
    for u, v, s, w in product(range(2), repeat=4):
        if u == v == 0:
            continue
        for x, y, z, z1 in product(range(8), repeat=4):
            g = (v * x) ^ (u * y)
            if g & 1:
                pivot = x if u else y
                if all((a ^ (b * pivot)) not in (0, g) for a, b in ((z, s), (z1, w))):
                    hits[1] += 1
                    if u and v:
                        hits[0] += 1
    for h, hit in enumerate(hits, start=1):
        rank = Fraction(3, 4)
        zeros = Fraction(sum(comb(2, i) for i in range(h)), 3)
        assert Fraction(hit, 2**16) == rank * zeros * Fraction(1, 2) * Fraction(3, 4)**2
    return hits


def density_floor(v):
    """Rational lower bound using only the inequalities of the proof."""
    k = v**10
    r = k*k + 1
    q = 1 << ((r-1) // v**3).bit_length()
    t = 1 << (v**6-1).bit_length()
    m, d, h = q*q // v, v**8, (r+q-1)//q + v*v
    mu = Fraction(r, q)
    b = t*h + d + 1
    copies = (k-1)//b
    assert t <= q and h <= r and 1 <= copies and copies*b <= k-1
    p = ((1 - Fraction(comb(r, 2), m*(d+1))) * (1 - Fraction(1, q*(q-1)))
         * (1 - mu/v**4) * Fraction(t-1, q) * (1 - Fraction(m, q*q)))
    # Use the true upper bound p_actual <= b/(r+1) in the overlap term.
    lower = copies * p - comb(copies, 2) * Fraction(b, r+1)**2
    assert 0 < lower <= Fraction(k-1, r+1)
    return (lower * r * 10**6 // k)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are active")
    fields = [(2, 3), (4, 7), (8, 11), (16, 19), (32, 37)]
    print("Arc-line tests", sum(check_arc(*pair) for pair in fields))
    print("Projection hits out of 65536", check_projection())
    for args in [(4, 2, 1, 0), (5, 2, 1, 1), (6, 2, 2, 1), (5, 4, 1, 0)]:
        print("Parent", args, "patterns and maximum", check_parent(*args))
    for scale in [4, 16, 256, 4096, 65536]:
        print("Scale", scale, "lower ratio in millionths", density_floor(scale))

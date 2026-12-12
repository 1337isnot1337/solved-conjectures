"""Small exact checks for the two-level eight-cycle construction."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from polynomial import add, spaces


def check_concurrency():
    # Translate the intersection of the first two affine spaces to zero.
    # The third offset lies in (L0 + L2) intersect (L1 + L2).
    directions = spaces()
    for x, y, z in combinations(directions, 3):
        left = {add(a, b) for a in x for b in z}
        right = {add(a, b) for a in y for b in z}
        assert left & right == z

    # With only k arms the conclusion can fail. Let k=3, with forms
    # X,Y,Z. Restrict coefficients to multiples of the cubic XYZ.
    # Three translated lines of slopes 0,1,2 can meet in three points.
    lines = [{(a, (j*a + offset) % 5) for a in range(5)}
             for j, offset in enumerate((0, 0, 1))]
    assert all(len(x & y) == 1 for x, y in combinations(lines, 2))
    assert not set.intersection(*lines)


def clique_size(adjacency):
    def visit(candidates, size, best):
        best = max(best, size)
        while size + candidates.bit_count() > best:
            bit = candidates & -candidates
            candidates ^= bit
            best = visit(candidates & adjacency[bit.bit_length() - 1],
                         size + 1, best)
        return best

    return visit((1 << len(adjacency)) - 1, 0, 0)


def check_two_witnesses():
    # 2 by 2 matrices X over F_2. The four possible slopes S are
    # two-bit column vectors. Encode (S,V) as 4*S+V.
    def matvec(x, s):
        lo = ((x & 3) & s).bit_count() % 2
        hi = ((x >> 2) & s).bit_count() % 2
        return lo + 2 * hi

    blocks = [{4*s + (u ^ matvec(x, s)) for s in range(4)}
              for x, u in product(range(16), range(4))]
    counts = Counter(v for block in blocks for v in block)
    assert set(counts) == set(range(16)) and set(counts.values()) == {16}
    assert all(len(b) == 4 for b in blocks)
    for threshold, expected in ((1, 16), (2, 4)):
        adj = [sum(1 << j for j, c in enumerate(blocks)
                   if i != j and len(b & c) >= threshold)
               for i, b in enumerate(blocks)]
        assert clique_size(adj) == expected

    # No pairwise condition within an arm. Test the repeated-index
    # step on all triples of arms using four actual subset indices.
    sample = [blocks[i] for i in (0, 4, 8, 16)]
    for uses in product(range(8), repeat=4):
        if any(uses[i] and uses[j] and (uses[i] | uses[j]).bit_count() >= 2
               and len(sample[i] & sample[j]) < 2
               for i, j in combinations(range(4), 2)):
            continue
        repeated = [s for s, mask in zip(sample, uses, strict=True)
                    if mask.bit_count() >= 2]
        assert all(len(b & c) >= 2 for b, c in combinations(repeated, 2))


def check_exponents(k):
    r, R = k*(k+1)//2, (k+1)*(k+2)//2
    a = F(1, 8*R)
    K = 32
    while True:
        r0 = K**6 + K
        s0 = 4*K*(K+1) + (2*K-1)*K**4 + K
        c = F(r*s0, r0+s0)
        if c < a/8:
            break
        K *= 2
    delta = F(r, 4*K**2*r0*(2*r0+3)*(r0+s0))
    b = min(a/8, delta/4)
    order = 2*R + 9*a + r
    degree = 2*r + a - b - 2*c
    small_tree = a + 4*r - 2*c
    many_arms = 2*a + 4*r - 4*c - delta
    gap = min(a - 2*c - 2*b, delta - 2*b)
    assert 2*degree - max(small_tree, many_arms) == gap > 0
    assert F(2, 3) - F(2, k) < degree/order < F(2, 3)


if __name__ == "__main__":
    check_concurrency()
    check_two_witnesses()
    for dimension in (*range(2, 65), 100, 1000, 10**6):
        check_exponents(dimension)
    print("Concurrency, three-line obstruction, subset systems and exponent checks passed.")

"""Finite checks for extremes.md. Use Python 3.12 with assertions enabled."""
from itertools import combinations, product
from collections import Counter


def planes_test():
    # Alternating 6 by 6 matrices are stored by the 15 strict upper entries.
    edges = list(combinations(range(6), 2))
    rows = [[(j, 1 << edges.index(tuple(sorted((i, j)))))
             for j in range(6) if j != i] for i in range(6)]

    def form(*pairs):
        return sum(1 << edges.index(p) for p in pairs)

    def rank(matrix):
        basis = {}
        for row in rows:
            v = sum(1 << j for j, bit in row if matrix & bit)
            while v:
                i = v.bit_length() - 1
                if i not in basis:
                    basis[i] = v
                    break
                v ^= basis[i]
        return len(basis)

    full = [rank(a) == 6 for a in range(1 << 15)]
    assert sum(full) == 13888
    for a, b, counts in (
        (form((2, 3), (4, 5)), form((0, 1), (4, 5)), (288, 672)),
        (form((2, 4), (3, 5)), form((0, 4), (1, 5)), (304, 768)),
    ):
        sub = (0, a, b, a ^ b)
        assert [rank(w) for w in sub] == [0, 4, 4, 4]
        good = {v for v in range(1 << 15) if all(full[v ^ w] for w in sub)}
        candidates = sorted({min(v ^ w for w in sub) for v in good})
        assert len(good) == 4 * len(candidates)
        pairs = 0
        for x, y in combinations(candidates, 2):
            if x ^ y not in good:
                continue
            pairs += 1
            for z in candidates:
                # Membership of all seven nonzero sums also forces independence.
                assert not (x ^ z in good and y ^ z in good and x ^ y ^ z in good)
        assert (len(candidates), pairs) == (counts[0], 3 * counts[1])
        print("Full-rank cosets, binary 2-spaces, binary 3-spaces:", *counts, 0)


def example(m):
    n = 2 * m
    size = 1 << n
    # x^4+x+1 and x^6+x+1
    def mul(a, b):
        value = 0
        while b:
            if b & 1:
                value ^= a
            b >>= 1
            a <<= 1
            if a & size:
                a ^= size | 3
        return value

    values = range(size)
    nz = range(1, size)
    assert all(len({mul(x, y) for y in values}) == size for x in nz)
    f = [mul(x, mul(x, x)) for x in values]
    assert all(len({f[x] ^ f[x ^ a] for x in values}) == size // 2 for a in nz)

    def bit(x, y):
        return (x & y).bit_count() % 2

    w = {}
    for b in nz:
        spectrum = {abs(sum((-1) ** (bit(a, x) ^ bit(b, f[x])) for x in values))
                    for a in values}
        assert spectrum in ({1 << m}, {0, 2 << m})
        w[b] = (max(spectrum)**2 // size - 1) // 3
    assert sum(w.values()) == (size - 1) // 3
    mu = Counter(f[x] ^ f[y] ^ f[x ^ y] for x, y in combinations(nz, 2) if y < x ^ y)
    assert 0 not in mu
    assert all(mu[t] == sum(w[b] for b in nz if not bit(b, t)) for t in nz)

    # Fourth-moment identity for the weights with one largest entry deleted.
    b0 = max(w, key=w.get)
    residual = [b for b in nz if b != b0 and w[b]]
    pairs = Counter(x ^ y for x, y in product(residual, repeat=2))
    moment = sum(sum((-1)**bit(t, x) for x in residual)**4 for t in values)
    assert moment == size * sum(c*c for c in pairs.values())
    print("Gold dimension", n, "multiplicities", sorted(Counter(mu.values()).items()))


if __name__ == "__main__":
    planes_test()
    example(2)
    example(3)

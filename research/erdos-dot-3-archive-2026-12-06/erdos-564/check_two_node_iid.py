"""Check the LCA reduction and finite exponent bounds for iid tree tables."""
from itertools import combinations
from math import comb, isqrt


def lca(x, y, m):
    depth = m - (x ^ y).bit_length()
    return depth, x >> (m - depth)


def above(u, v):
    a, x = u
    b, y = v
    return a < b and y >> (b - a) == x


def check_lca():
    count = 0
    for m in range(1, 4):
        n = 1 << m
        for mask in range(1 << n):
            leaves = [x for x in range(n) if (mask >> x) & 1]
            branching = {lca(x, y, m) for x, y in combinations(leaves, 2)}
            actual = set()
            for x, y, z in combinations(leaves, 3):
                u = lca(x, z, m)
                v = max(lca(x, y, m), lca(y, z, m))
                assert above(u, v)
                actual.add((u, v))
            assert actual == {(u, v) for u in branching for v in branching if above(u, v)}
            if leaves:
                h = max(sum(x >> (m - a) == v for a, v in branching) for x in leaves)
                assert len(branching) == len(leaves) - 1
                assert len(leaves) <= 1 << h
            count += 1
    return count


def lower_height(m):
    s = (4 * m - 1).bit_length()
    h, depth = 1, 0
    while depth + 1 + h + s < m:
        depth += 1 + h + s
        h += 1
    return h


def upper_height(m):
    # First h for which the union bound on any chain of h falls below 2^-20.
    def works(h):
        return comb(m, h).bit_length() + m + 21 <= h * (h - 1) // 2
    left, right = 1, min(m + 1, 4 * isqrt(m) + 20)
    while right < m + 1 and not works(right):
        right = min(m + 1, 2 * right)
    while left < right:
        h = (left + right) // 2
        if works(h):
            right = h
        else:
            left = h + 1
    return left


if __name__ == "__main__":
    print("leaf subsets checked:", check_lca())
    for m in (100, 1000, 10000, 100000, 1000000):
        print(m, lower_height(m), upper_height(m))

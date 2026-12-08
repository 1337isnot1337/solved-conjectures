"""Verify counts for the full-singleton address model."""
from collections import Counter
from itertools import combinations
from check_two_node_iid import lca


def address(x, y, z, m):
    a = lca(x, y, m)
    b = lca(y, z, m)
    return (a, z) if a[0] > b[0] else (b, x)


def signature(leaves, m, intrinsic_depth=0):
    if len(leaves) == 1:
        return ".", (), intrinsic_depth
    d, prefix = lca(leaves[0], leaves[-1], m)
    boundary = ((prefix << 1) | 1) << (m - d - 1)
    left = [x for x in leaves if x < boundary]
    right = [x for x in leaves if x >= boundary]
    a, da, pa = signature(left, m, intrinsic_depth + 1)
    b, db, pb = signature(right, m, intrinsic_depth + 1)
    return (a, b), (d,) + da + db, pa + pb


def check():
    total = group_count = comb_count = 0
    for m in range(1, 5):
        groups = Counter()
        domain = range(1 << m)
        for n in range(1, len(domain) + 1):
            for S in combinations(domain, n):
                shape, depths, P = signature(S, m)
                required = {address(*t, m) for t in combinations(S, 3)}
                assert len(required) == n * (n - 1) - P
                groups[n, shape, depths] += 1
                total += 1
        for (n, _, depths), cnt in groups.items():
            assert cnt == 1 << (n * m - sum(depths) - 2 * (n - 1))
        group_count += len(groups)
    for m in range(2, 10):
        for n in range(3, m + 2):
            outer = [1 << (m - i - 1) for i in range(n - 1)]
            S = sorted([0] + outer)
            found = {address(*t, m) for t in combinations(S, 3)}
            expected = {((j, 0), x) for i, x in enumerate(outer) for j in range(i + 1, n - 1)}
            assert found == expected
            comb_count += 1
    print("leaf sets, embedding groups, comb cases:", total, group_count, comb_count)


if __name__ == "__main__":
    check()

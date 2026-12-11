"""Enumerate the strong routing hypotheses and test all simple cycles directly."""

from itertools import combinations, combinations_with_replacement, permutations
from math import perm


def families(n):
    # The right vertices are 0,...,n-1, z = 0. Repeated left rows are allowed.
    # Relabel anchors first, and quotient by left permutations other than w.
    for k in range(1, n + 1):
        anchors = (1 << k) - 1
        options = [x for x in range(1 << n)
                   if x.bit_count() >= 2 and x & anchors]
        pairs = [1 | (1 << b) for b in range(1, n)]
        for p in range(2, 6):
            for rows in combinations_with_replacement(options, p):
                if any(sum((x & pair) == pair for x in rows) < 2 for pair in pairs):
                    continue
                if any(not any(x >> i & x >> j & 1 for x in rows)
                       for i, j in combinations(range(1, k), 2)):
                    continue
                yield k, ((1 << n) - 1, *rows)


def cycles(n):
    # For each pair of distinct edges, precompute the edge sets of all
    # eligible simple cycles of the complete bipartite graph containing it.
    full = set()
    for r in range(2, 5):
        for left in permutations(range(6), r):
            if left[0] != min(left):
                continue
            for right in permutations(range(n), r):
                if right[0] > right[-1]:
                    continue
                full.add(sum((1 << (n * left[i] + b)) |
                             (1 << (n * left[(i + 1) % r] + b))
                             for i, b in enumerate(right)))
    assert len(full) == sum(perm(6, r) * perm(n, r) // (2 * r) for r in range(2, 5))
    table = {pair: [] for pair in combinations(range(6 * n), 2)}
    for mask in sorted(full, key=int.bit_count):
        for i, j in combinations([v for v in range(6 * n) if mask >> v & 1], 2):
            incident = i // n == j // n or i % n == j % n
            if not incident or mask.bit_count() <= 6:
                table[i, j].append(mask)
    return table


def uncovered(n, table, rows):
    graph = sum(row << (n * i) for i, row in enumerate(rows))
    edges = [i for i in range(graph.bit_length()) if graph >> i & 1]
    return [(i, j) for i, j in combinations(edges, 2)
            if not any(c & graph == c for c in table[i, j])]


def main():
    counts = []
    for n in range(2, 6):
        table = cycles(n)
        # With just the anchor-to-anchor link, the two outer edges at w
        # in this chain of three pairs require eight steps.
        if n == 4:
            chain = (15, 3, 6, 12)
            assert (0, 3) in uncovered(n, table, chain)
        count = 0
        seen = set()
        for k, rows in families(n):
            if rows not in seen:
                missing = uncovered(n, table, rows)
                assert not missing, (n, k, rows, missing)
                seen.add(rows)
            count += 1
        counts.append((n, count, len(seen)))
    assert counts == [(2, 8, 4), (3, 124, 49), (4, 2688, 881), (5, 65015, 17822)]
    print("Right size, anchor configurations, distinct row lists:", counts)


if __name__ == "__main__":
    main()

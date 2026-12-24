"""Enumerate loopless labelled digraphs after thinning each out-row to d."""

from functools import cache, reduce
from itertools import combinations, product
from math import comb
from operator import or_


def check(n):
    pairs = list(combinations(range(n), 2))
    offset = len(pairs)
    edges = {e: 1 << j for j, e in enumerate(pairs)}
    edges.update({(v, u): edges[u, v] << offset for u, v in pairs})
    incident = [sum(1 << j for j, e in enumerate(pairs) if v in e) for v in range(n)]

    @cache
    def matching(mask):
        if not mask:
            return 0
        edge = mask & -mask
        u, v = pairs[edge.bit_length() - 1]
        unused = mask & ~(incident[u] | incident[v])
        return max(matching(mask ^ edge), 1 + matching(unused))

    inspected = 0
    for d in range(n):
        rows = [
            [sum(edges[v, w] for w in cols) for cols in combinations(set(range(n)) - {v}, d)]
            for v in range(n)
        ]
        minimum = n
        for digraph in product(*rows):
            mask = reduce(or_, digraph)
            minimum = min(minimum, matching(mask & (mask >> offset)))
            inspected += 1
        for k in range(1, n // 2 + 1):
            p = 2 * k - 1
            predicted = d >= p and 2*d > n+k-2 and comb(n-p, 2) < p + n*(d-p)
            assert (minimum >= k) == predicted, (n, d, k, minimum)
    assert inspected == sum(comb(n - 1, d) ** n for d in range(n))
    return inspected


if __name__ == "__main__":
    print("Checked", sum(check(n) for n in range(2, 7)), "digraphs of orders 2 through 6.")

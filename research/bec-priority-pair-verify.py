"""Audit the local-minimum pair inequality on every five-vertex graph."""

from itertools import combinations, permutations
from math import comb, factorial


def verify():
    n = 5
    pairs = tuple(combinations(range(n), 2))
    orders = tuple(permutations(range(n)))
    cases = 0
    for mask in range(1 << len(pairs)):
        closed = [1 << u for u in range(n)]
        for e, (u, v) in enumerate(pairs):
            if (mask >> e) & 1:
                closed[u] |= 1 << v
                closed[v] |= 1 << u
        counts = [0] * n
        joint = {e: 0 for e in pairs if not (closed[e[0]] >> e[1]) & 1}
        for order in orders:
            seen, local = 0, 0
            for u in order:
                if not closed[u] & seen:
                    counts[u] += 1
                    local |= 1 << u
                seen |= 1 << u
            for u, v in joint:
                joint[u, v] += ((local >> u) & 1) & ((local >> v) & 1)
        for u, count in enumerate(counts):
            assert count * closed[u].bit_count() == factorial(n)
        for (u, v), count in joint.items():
            assert count * factorial(n) >= counts[u] * counts[v]
            cases += 1
    for z in range(100):
        assert max(0, z - 1) >= comb(z, 2) - comb(z, 3)
    assert cases == 5120
    print(f"Checked {cases} graph/nonadjacent-pair priority cases.")


if __name__ == "__main__":
    verify()

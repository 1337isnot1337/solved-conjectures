"""Enumerate rooted graphs through six vertices and check short path unions.

All objects here are unweighted. These tests are separate from the proofs.
"""

from collections import Counter, deque
from itertools import combinations


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def check(n, edges, mask, counts):
    adj = [[] for _ in range(n)]
    for i, (x, y) in enumerate(edges):
        if mask >> i & 1:
            adj[x].append((y, 1 << i))
            adj[y].append((x, 1 << i))

    def extend(path, used):
        if path[-1] == 1:
            yield (len(path) - 1, path, used)
            return
        for y, bit in adj[path[-1]]:
            if y not in path:
                yield from extend(path + (y,), used | bit)

    paths = sorted(extend((0,), 0))
    if not paths:
        return
    counts["connected terminals"] += 1
    def distances(root):
        d = {root: 0}
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v, _ in adj[u]:
                if v not in d:
                    d[v] = d[u] + 1
                    queue.append(v)
        return d

    ds, dt = distances(0), distances(1)
    costs = {}
    for length, path, _ in paths:
        for v in path:
            costs.setdefault(v, length)
    for i, (x, y) in enumerate(edges):
        if mask >> i & 1 and x in costs and y in costs:
            threshold = max(costs[x], costs[y])
            together = any(x in p and y in p for l, p, _ in paths if l <= threshold)
            first = next(l for l, _, used in paths if used >> i & 1)
            assert first == threshold + (not together)
            if abs(costs[x] - costs[y]) >= 3:
                later = x if costs[x] > costs[y] else y
                assert all(used >> i & 1 for l, p, used in paths
                           if l == threshold and later in p)
            counts["edge thresholds"] += 1
    support = 0
    prefix = []
    for bound in sorted({length for length, _, _ in paths}):
        for length, _, used in paths:
            if length == bound:
                support |= used
                prefix.append(used)
        vertices = {v for v in costs if costs[v] <= bound}
        assert rank(p ^ prefix[0] for p in prefix) == support.bit_count() - len(vertices) + 1
        counts["supports"] += 1
        if all((p.bit_count() - bound) % 2 == 0 for p in prefix):
            colors = {}
            for length, path, _ in paths:
                if length > bound:
                    break
                for i, v in enumerate(path):
                    assert colors.setdefault(v, i % 2) == i % 2
            counts["constant parity"] += 1

        # A last step on a geodesic to a covered site is covered.
        for x in vertices:
            for y, bit in adj[x]:
                if ds[y] < ds[x] or dt[y] < dt[x]:
                    assert support & bit

        # Every path not using just the support has cost at least next_cost.
        next_cost = next((length for length, _, used in paths if used & ~support), None)
        if next_cost is None:
            continue
        gap = next_cost - bound
        if gap > 1:
            counts["outside gap"] += 1

        def ears(x, path):
            v = path[-1]
            for y, bit in adj[v]:
                if support & bit or y in path:
                    continue
                if y not in vertices:
                    yield from ears(x, path + (y,))
                elif x < y:
                    yield path + (y,)

        for x in vertices:
            for ear in ears(x, (x,)):
                counts["ears"] += 1
                h = len(ear) - 1
                y = ear[-1]
                difference = max(abs(ds[x] - ds[y]), abs(dt[x] - dt[y]))
                assert h >= gap + difference
                if difference:
                    counts["strengthened bounds"] += 1
                if h == gap + difference:
                    counts["metric equalities"] += 1
                if h == gap:
                    counts["tight ears"] += 1
                    assert costs[x] == costs[y] == bound
                    assert not any(x in p and y in p for l, p, _ in paths if l <= bound)


def main():
    total = Counter()
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            check(n, edges, mask, total)
            total["graphs"] += 1
    print(sorted(total.items()))


if __name__ == "__main__":
    main()

"""Check the deletion count for all labelled graphs through order six."""

from functools import cache
from itertools import combinations


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def forbidden(n, q, edge):
    """Edge masks of the graph K_{2,q} plus an edge on its q-side."""
    copies = set()
    for a, b in combinations(range(n), 2):
        rest = [i for i in range(n) if i != a and i != b]
        for part in combinations(rest, q):
            mask = sum(edge[x, y] for x in (a, b) for y in part)
            for x, y in combinations(part, 2):
                copies.add(mask | edge[x, y])
    return copies


def check(n):
    pairs = list(combinations(range(n), 2))
    edge = {(a, b): 1 << i for i, (a, b) in enumerate(pairs)}
    edge.update({(b, a): bit for (a, b), bit in list(edge.items())})
    patterns = {q: forbidden(n, q, edge) for q in (3, 4)}
    free = {3: 0, 4: 0}
    for mask in range(1 << len(pairs)):
        adj = [0] * n
        for i in vertices(mask):
            x, y = pairs[i]
            adj[x] |= 1 << y
            adj[y] |= 1 << x
        # Every pair is charged by at most the edges in its common neighbourhood.
        limits = {}
        for x, y in pairs:
            common = adj[x] & adj[y]
            limits[x, y] = sum((adj[w] & common).bit_count()
                               for w in vertices(common)) // 2
        for q, copies in patterns.items():
            if any(mask & f == f for f in copies):
                continue
            free[q] += 1
            assert sum(limits.values()) <= choose2(q - 1) * len(pairs)
            for x, y in pairs:
                if limits[x, y]:
                    assert (adj[x] & adj[y]).bit_count() < q
        # Count directly at every step, including every maximum-degree tie.
        @cache
        def visit(active):
            if active.bit_count() <= n - n // 2:
                return 0
            degrees = {v: (adj[v] & active).bit_count() for v in vertices(active)}
            maximum = max(degrees.values())
            best = 0
            for v, d in degrees.items():
                if d != maximum:
                    continue
                s = active & adj[v]
                charge = sum(choose2((adj[w] & s).bit_count()) for w in vertices(s))
                best = max(best, charge + visit(active ^ (1 << v)))
            return best

        assert visit((1 << n) - 1) <= sum(limits.values())
        visit.cache_clear()
    return free


def choose2(x):
    return x * (x - 1) // 2


if __name__ == "__main__":
    for order in range(1, 7):
        print(order, 1 << choose2(order), check(order))

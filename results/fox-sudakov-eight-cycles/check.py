"""Finite checks for the layered-path and opposite-arc arguments.

Run with Python 3.12 or later. No third-party packages are required.
"""

from itertools import combinations, permutations, product


def edges(path):
    return {tuple(sorted(e)) for e in zip(path, path[1:])}


def internal(graph):
    """Enumerate simple cycles by DFS, then check pair coverage directly."""
    adj = {}
    for a, b in graph:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    together = {e: {e} for e in graph}

    def walk(path):
        for y in adj[path[-1]]:
            if y == path[0] and len(path) >= 4:
                cycle = edges((*path, y))
                for e in cycle:
                    together[e].update(cycle)
            elif y > path[0] and y not in path and len(path) < 8:
                walk((*path, y))

    for start in adj:
        walk((start,))
    return all(covered == graph for covered in together.values())


def check_layering():
    # The anchor has its own three vertices. Check every family of paths
    # on the remaining 2 by 2 by 2 middle layers, including spliced edges.
    anchor = edges((0, 7, 8, 9, 10))
    paths = [edges((0, a, b, c, 10)) for a, b, c in product((1, 2), (3, 4), (5, 6))]
    assert not internal(paths[0] | paths[-1] | edges((10, 11)))
    for mask in range(1, 1 << len(paths)):
        union = set(anchor)
        for i, path in enumerate(paths):
            if mask >> i & 1:
                union |= path
        assert internal(union), mask
    # A shared middle vertex without an anchor can be an articulation.
    assert not internal(edges((0, 1, 3, 5, 10)) | edges((0, 2, 3, 6, 10)))
    return (1 << len(paths)) - 1


def check_bipartite():
    # Enumerate all labelled graphs on 4+4 vertices using edge bit sets.
    # Precompute the individual cycles independently of the distance tests.
    vertices = range(8)
    left, right = range(4), range(4, 8)

    def bit(a, b):
        return 1 << (4 * a + b - 4)

    cycles = set()
    for r in range(2, 5):
        for aa in permutations(left, r):
            for bb in permutations(right, r):
                cycles.add(sum(bit(a, b) + bit(aa[i - 1], b)
                               for i, (a, b) in enumerate(zip(aa, bb))))
    assert len(cycles) == 36 + 96 + 72
    # covered[mask] records which edge pairs occur in at least one
    # cycle contained in mask, propagated from all cycle submasks.
    pair_id = {a | b: 1 << i for i, (a, b) in enumerate(
        combinations([1 << j for j in range(16)], 2))}
    covered = [0] * (1 << 16)
    need = [0] * (1 << 16)
    for mask in range(1, 1 << 16):
        e = mask & -mask
        rem = mask ^ e
        need[mask] = need[rem]
        while rem:
            f = rem & -rem
            need[mask] |= pair_id[e | f]
            rem ^= f
        if mask in cycles:
            covered[mask] = need[mask]
    for j in range(16):
        for mask in range(1 << 16):
            if mask & (1 << j):
                covered[mask] |= covered[mask ^ (1 << j)]

    n_graphs = n_far = 0
    for mask in range(1 << 16):
        if mask.bit_count() < 2 or need[mask] != covered[mask]:
            continue
        n_graphs += 1
        adj = [set() for _ in vertices]
        for a, b in product(left, right):
            if mask & bit(a, b):
                adj[a].add(b)
                adj[b].add(a)
        active = {x for x in vertices if adj[x]}
        assert min(len(adj[x]) for x in active) >= 2
        for x, y in combinations(sorted(active), 2):
            if (x < 4) != (y < 4):
                assert y in adj[x] or any(adj[t] & adj[y] for t in adj[x])
            elif not adj[x] & adj[y]:
                mids = {z for z in active - {x, y}
                        if adj[x] & adj[z] and adj[y] & adj[z]}
                assert len(mids) >= 2
                paths = sum(len(adj[x] & adj[z]) * len(adj[y] & adj[z]) for z in mids)
                assert paths >= max(len(adj[x]), len(adj[y]))
                n_far += 1
    assert n_far > 0
    return n_graphs, n_far


if __name__ == "__main__":
    families = check_layering()
    graphs, pairs = check_bipartite()
    print(f"{families} anchored families passed. Among 65,536 bipartite graphs, "
          f"{graphs} qualified and {pairs} opposite pairs at distance four passed.")

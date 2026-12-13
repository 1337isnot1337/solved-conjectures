"""Small independent cycle check for WELDS.md. Python 3.12+, standard library."""
from itertools import combinations


def runs(n):
    return (n ^ (n >> 1)).bit_count()


def incidence(h, x, y):
    # Terminals numbered 0..2^(h-1)-1 on each side. A path to the root
    # is represented by its edges. The heaps have roots +1 and -1.
    w = 1 << (h - 1)
    u, v = w + x, -w - y
    edges = {(u, v)}
    for t, sign in ((u, 1), (-v, -1)):
        while t > 1:
            edges.add((sign * t, sign * (t // 2)))
            t //= 2
    return edges


def dyadic_cycle(chosen):
    # In a tree an edge set with prescribed odd boundary is unique.
    edges = set()
    for path in chosen:
        edges ^= path
    k = len(edges)
    if k < 4 or k & (k - 1):
        return False
    adj = {}
    for x, y in edges:
        adj.setdefault(x, []).append(y)
        adj.setdefault(y, []).append(x)
    if any(len(v) != 2 for v in adj.values()):
        return False
    reached = set()
    stack = [next(iter(adj))]
    while stack:
        x = stack.pop()
        if x not in reached:
            reached.add(x)
            stack.extend(adj[x])
    return len(reached) == k


def check(h):
    w = 1 << (h - 1)
    paths = [incidence(h, x, y) for x in range(w) for y in range(w)]
    obstructions = [
        sum(1 << i for i in indices)
        for k in (2, 4)
        for indices in combinations(range(w * w), k)
        if dyadic_cycle(paths[i] for i in indices)
    ]
    ports = [((1 << w) - 1) << (i * w) for i in range(w)]
    ports += [sum(1 << (i + j * w) for j in range(w)) for i in range(w)]
    checked = best = 0
    for mask in range(1 << (w * w)):
        if any((mask & p).bit_count() > 2 for p in ports):
            continue
        checked += 1
        if any(mask & f == f for f in obstructions):
            continue
        m = mask.bit_count()
        best = max(best, m)
        assert (2 * w - m) * (2 + 3 * runs(h - 1)) >= 2 * w
    print("h", h, "valid graphs", checked, "maximum surviving links", best)


if __name__ == "__main__":
    for height in range(1, 4):
        check(height)

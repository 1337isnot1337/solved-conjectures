"""Replay the mixed two-vertex splice and the arbitrarily large four-wire examples."""

from collections import Counter
from itertools import combinations, permutations, product


def check_rank_certificate():
    sockets = set(range(8))
    inputs, outputs = set(range(4)), set(range(4, 8))
    reference = (1,) * 4 + (-1,) * 4
    rows = [r for r in product((-1, 1), repeat=8)
            if r[0] == 1 and sum(r) % 3 == 0 and r != reference]
    partitions = []
    for size in (3, 4):
        for labels in combinations(range(8), size):
            side = set(labels)
            other = sockets - side
            if size == 4 and 0 not in side:
                continue
            if side & inputs and side & outputs and other & inputs and other & outputs:
                partitions.append(side)
    masks = [sum(1 << j for j, side in enumerate(partitions) if sum(r[i] for i in side) % 3 == 0)
             for r in rows]
    minimum = min((a & b).bit_count() for a, b in product(masks, repeat=2))
    assert (len(rows), len(partitions), minimum) == (42, 82, 3)
    return len(rows)**2


def check_wire_patterns(tetrahedron):
    if tetrahedron:
        internal = list(combinations(range(4), 2))
        ins, outs = (0, 0, 1, 1), (2, 2, 3, 3)
    else:
        internal = [(0, 1)]
        ins, outs = (0, 0, 0, 1), (1, 1, 1, 0)
    n = 4 if tetrahedron else 2
    feasible = set()
    for values in product((-1, 1), repeat=len(internal)):
        b = [0] * n
        for (u, v), value in zip(internal, values):
            b[u] += value
            b[v] -= value
        feasible.add(tuple(x % 3 for x in b))
    if tetrahedron:
        assert feasible == {b for b in product(range(3), repeat=4) if any(b) and sum(b) % 3 == 0}
    counts = []
    for p in permutations(range(4)):
        hits = 0
        for values in product((-1, 1), repeat=4):
            b = [0] * n
            for i, value in enumerate(values):
                b[ins[i]] += value
                b[outs[p[i]]] -= value
            hits += tuple(x % 3 for x in b) in feasible
        counts.append(hits)
    assert max(counts) == (14 if tetrahedron else 10)
    return len(counts) * 16


BASE = ((-1, -1), (1, 1), (1, 1), (1, -1), (-1, -1), (-1, 1), (-1, 1), (1, 1), (1, 1))
EXTRA = ((-1, -1), (1, 1), (1, 1), (1, -1), (-1, 1), (1, 1))


def host(blocks, tetrahedron):
    signs = BASE + EXTRA * blocks
    n = len(signs)
    cap = [(0, 3)]
    cap.extend((a + j, a + j + 3) for a in range(9, n, 6) for j in range(3))
    for i, pair in enumerate(signs):
        for offset, sign in enumerate(pair, 1):
            j = (i + offset) % n
            cap.append((i, j) if sign == 1 else (j, i))
    edges = cap + [(n + v, n + u) for u, v in cap]
    edges.extend((i, n + i) for i in (6, 7))
    a, b, c, d = range(2*n, 2*n + 4)
    if tetrahedron:
        edges.extend([(1, a), (2, a), (4, b), (5, b),
                      (c, n+1), (c, n+2), (d, n+4), (d, n+5),
                      (a, b), (b, c), (c, d), (d, a), (c, a), (d, b)])
        middle = [b, c, d]
    else:
        edges.extend([(1, a), (2, a), (5, a), (4, b),
                      (b, n+1), (b, n+2), (b, n+4), (a, n+5), (b, a)])
        middle = [b]
    path = [8, 9 % n]
    for first in range(9, n, 6):
        path.extend([first + 3, first + 4, (first + 6) % n])
    path.extend([3, 4])
    path = path + middle + [n + i for i in reversed(path)]
    assert all(edge in edges for edge in zip(path, path[1:]))
    assert len(path) == len(set(path))
    return n, edges, path


def check_cuts(n, edges, total, tetrahedron):
    """Independently enumerate every physical cut, recording tight source shores."""
    neighbors = [0] * total
    divergence = [0] * total
    for u, v in edges + [(8, n+8)]:
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u
    for u, v in edges:
        divergence[u] += 1
        divergence[v] -= 1
    width = net = mask = 0
    tight = []
    for step in range(1, 1 << total):
        bit = step & -step
        i = bit.bit_length() - 1
        sign = -1 if mask & bit else 1
        width += sign * (5 - 2*(neighbors[i] & mask).bit_count())
        net += sign * divergence[i]
        mask ^= bit
        size = mask.bit_count()
        if size == total:
            continue
        assert width >= (5 if size in (1, total-1) else 6)
        if width == 7 and net == 6 and mask & (1 << 8) and not mask & (1 << (n+8)):
            tight.append(mask)
    left = (1 << n) - 1
    middle = ((1 << (4 if tetrahedron else 2)) - 1) << (2*n)
    assert left in tight and left | middle in tight
    assert all(t == left or t == left | middle or t & left != left or t & ~(left | middle)
               for t in tight)
    return (1 << total) - 2


def main():
    rows = check_rank_certificate()
    signs = sum(check_wire_patterns(t) for t in (False, True))
    cuts = instances = 0
    for blocks, tetrahedron in product((0, 1, 2, 5, 16), (False, True)):
        n, private, path = host(blocks, tetrahedron)
        total = 2*n + (4 if tetrahedron else 2)
        graph = private + [(n+8, 8)]
        degree = Counter(v for edge in graph for v in edge)
        assert len(degree) == total and set(degree.values()) == {5}
        assert len({tuple(sorted(e)) for e in graph}) == len(graph)
        div = [0] * total
        for u, v in private:
            div[u] += 1
            div[v] -= 1
        assert all(x % 3 == 0 for x in div)
        for u, v in list(zip(path, path[1:])) + [(n+8, 8)]:
            div[u] += 1
            div[v] -= 1
        assert all(x % 3 == 0 for x in div)
        if blocks == 0:
            cuts += check_cuts(n, private, total, tetrahedron)
        instances += 1
    print(f"{rows} rank-two basis tests, {signs} physical wire assignments, "
          f"{instances} simple quintic hosts, {cuts} exhaustive physical cuts")


if __name__ == '__main__':
    main()

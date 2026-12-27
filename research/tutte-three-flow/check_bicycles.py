"""A simple 5-edge-connected example for the bicycle repartition, Python 3.10+."""
from collections import Counter


def path(order):
    return list(zip(order, order[1:]))


def cycle(order):
    return path(order + [order[0]])


def graph():
    edges = cycle([0, 1, 2, 3, 4]) + cycle([0, 5, 6, 7, 8])
    edges += path([0, 9, 10, 11, 12, 13, 14])
    edges += path(list(range(15, 26)))
    edges += cycle([15, 26, 27]) + cycle([25, 28, 29])
    for base, targets in [(1, [16, 18, 21, 23]), (5, [17, 19, 22, 24])]:
        edges += [(base + i, t) for i in range(4) for j, t in enumerate(targets) if i != j]
    rows = [[15, 26, 20], [25, 27, 20], [26, 27, 28],
            [15, 25, 29], [27, 28, 29], [26, 28, 29, 20]]
    edges += [(v, w) for v, row in enumerate(rows, 9) for w in row]
    return edges


def connectivity(edges, n):
    """Send unit-capacity flows from 0 to each other vertex using residual arcs."""
    best = len(edges)
    for target in range(1, n):
        residual = [Counter() for _ in range(n)]
        for v, w in edges:
            residual[v][w] += 1
            residual[w][v] += 1
        value = 0
        while True:
            parent = {0: None}
            queue = [0]
            for v in queue:
                for w, amount in residual[v].items():
                    if amount and w not in parent:
                        parent[w] = v
                        queue.append(w)
            if target not in parent:
                break
            value += 1
            w = target
            while w:
                v = parent[w]
                residual[v][w] -= 1
                residual[w][v] += 1
                w = v
        best = min(best, value)
    return best


def can_orient(edges, first):
    """Try matching edges to head slots with a bipartite augmenting path search."""
    owner = {}

    def assign(i, seen):
        for v in edges[i]:
            for slot in range(1 if v in first else 4):
                key = (v, slot)
                if key in seen:
                    continue
                seen.add(key)
                if key not in owner or assign(owner[key], seen):
                    owner[key] = i
                    return True
        return False

    if not all(assign(i, set()) for i in range(len(edges))):
        return False
    assert set(owner.values()) == set(range(len(edges)))
    assert all(v in edges[i] for (v, slot), i in owner.items())
    return True


def components(edges, side):
    left = set(side)
    result = []
    while left:
        queue = [left.pop()]
        for v in queue:
            for u, w in edges:
                if v in (u, w) and u + w - v in left:
                    queue.append(u + w - v)
                    left.remove(queue[-1])
        count = sum(v in queue and w in queue for v, w in edges)
        result.append((len(queue), count))
    return sorted(result)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    edges = graph()
    vertices = set(range(30))
    assert all(v != w for v, w in edges)
    assert len({tuple(sorted(e)) for e in edges}) == len(edges)
    assert Counter(v for e in edges for v in e) == Counter({v: 5 for v in vertices})
    assert connectivity(edges, 30) == 5

    first = set(range(15))
    assert components(edges, first) == [(15, 16)]
    assert components(edges, vertices - first) == [(15, 16)]
    assert not can_orient(edges, first)
    pairs = [(p, q) for p in first for q in vertices - first]
    successes = sum(can_orient(edges, (first - {p}) | {q}) for p, q in pairs)
    print("single swaps giving the required orientation", successes, "of", len(pairs))
    assert successes == 0

    repartition = (first - set(range(1, 9))) | (set(range(16, 25)) - {20})
    assert len(repartition) == 15
    assert components(edges, repartition) == [(4, 3), (4, 3), (7, 6)]
    assert components(edges, vertices - repartition) == [(1, 0), (3, 3), (3, 3), (4, 3), (4, 3)]
    assert can_orient(edges, repartition)
    print("simple 5-edge-connected graph, 30 vertices, successful repartition")


if __name__ == "__main__":
    main()

"""Check a physical uniform socket matroid and the resulting triangle-tree flows."""

from itertools import combinations, product


def exterior():
    edges = {(v, v ^ (1 << i)) for v in range(32) for i in range(5) if v < (v ^ (1 << i))}
    # The two edges at the end are exchanged for one edge of each sign.
    starts = (0, 3, 5, 10, 12, 1, 14)
    removed = [(v, v + 16) for v in starts]
    edges.difference_update(removed)
    first, second = (sorted(edge, key=lambda v: v.bit_count() % 2) for edge in removed[-2:])
    edges.update(tuple(sorted(pair)) for pair in zip(first, second))
    return sorted(edges), [v for edge in removed[:-2] for v in edge]


def realize(edges, sockets, outward):
    # Assign each ordinary edge to one physical tail slot by augmenting paths.
    need = [4 if v.bit_count() % 2 == 0 else 1 for v in range(32)]
    for i in outward:
        need[sockets[i]] -= 1
    assert min(need) >= 0 and sum(need) == len(edges)
    slots = [[(v, j) for j in range(count)] for v, count in enumerate(need)]
    assigned = {}

    def augment(i, seen):
        for v in edges[i]:
            for slot in slots[v]:
                if slot in seen:
                    continue
                seen.add(slot)
                if slot not in assigned or augment(assigned[slot], seen):
                    assigned[slot] = i
                    return True
        return False

    if not all(augment(i, set()) for i in range(len(edges))):
        return False
    tails = [None] * len(edges)
    for (v, _), i in assigned.items():
        assert v in edges[i]
        tails[i] = v
    assert [tails.count(v) for v in range(32)] == need
    return True


def shore_lifts(outward):
    shore_edges = [(a, b) for a in range(4) for b in range(a + 1, 4) if b-a <= 2]
    shore_owners = [v for v in range(4) for _ in range(5-sum(v in e for e in shore_edges))]
    assert len(shore_owners) == 10
    initial = [0] * 4
    for i, v in enumerate(shore_owners):
        initial[v] += i not in outward
    count = 0
    for ends in product(range(2), repeat=len(shore_edges)):
        total = initial.copy()
        for edge, side in zip(shore_edges, ends):
            total[edge[side]] += 1
        count += all(value in (1, 4) for value in total)
    return count


def main():
    edges, sockets = exterior()
    assert len(set(sockets)) == 10 and len(edges) == 75
    assert sum((a.bit_count()-b.bit_count()) % 2 == 0 for a, b in edges) == 2
    for v in range(32):
        assert sum(v in edge for edge in edges) + sockets.count(v) == 5
    bases = [set(row) for row in combinations(range(10), 5)]
    assert all(realize(edges, sockets, row) for row in bases)
    proper_splits = 0
    for size in range(2, 9):
        for labels in combinations(range(10), size):
            counts = {len(row.intersection(labels)) for row in bases}
            assert len(counts) == min(size, 10-size)+1
            proper_splits += 1
    lifts = [shore_lifts(row) for row in bases]
    assert sum(lifts) > 0
    print(f'{len(bases)} physical middle-rank bases, {proper_splits} labeled 2+2 cuts, '
          f'{sum(value > 0 for value in lifts)} extendable rows, {sum(lifts)} shore lifts')


if __name__ == '__main__':
    main()

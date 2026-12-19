"""Exhaust the routing lemma through 5 by 5, up to relabelling."""
from itertools import combinations, combinations_with_replacement, permutations


def masks(parts):
    # The columns include a universal column marked y. Vertex 0 is x.
    full = (1 << parts) - 1
    other = [mask for mask in range(1, full + 1) if mask.bit_count() >= 2]
    transforms = []
    for perm in permutations(range(1, parts)):
        relabel = (0, *perm)
        transforms.append({
            mask: sum(1 << relabel[i] for i in range(parts) if mask >> i & 1)
            for mask in other
        })
    for count in range(5):
        for cols in combinations_with_replacement(other, count):
            cover = 1
            for col in cols:
                if col & 1:
                    cover |= col
            if cover != full:
                continue
            if all(cols <= tuple(sorted(perm[c] for c in cols)) for perm in transforms):
                yield (full, *cols)


def coverage(rows, columns):
    # Record pair co-occurrence by enumerating all simple cycles in the graph.
    adj = [[] for _ in range(rows + len(columns))]
    edges = []
    for j, mask in enumerate(columns, rows):
        for i in range(rows):
            if mask >> i & 1:
                adj[i].append((j, len(edges)))
                adj[j].append((i, len(edges)))
                edges.append({i, j})
    short = [0] * len(edges)
    all_cycles = [0] * len(edges)

    def visit(start, here, seen, path):
        for v, index in adj[here]:
            if v == start and len(path) >= 3:
                cycle = path + [index]
                mask = sum(1 << i for i in cycle)
                for i in cycle:
                    all_cycles[i] |= mask
                    if len(cycle) <= 6:
                        short[i] |= mask
            elif v > start and v not in seen and len(path) < 9:
                visit(start, v, seen | {v}, path + [index])

    for i in range(rows):
        visit(i, i, {i}, [])
    for i, j in combinations(range(len(edges)), 2):
        assert all_cycles[i] >> j & 1, (rows, columns, edges[i], edges[j])
        if edges[i] & edges[j]:
            assert short[i] >> j & 1
    return edges, short


def check_conflicts():
    # A third vertex may itself be available as a common neighbor.
    # Any external witness gives no outgoing conflict inside the tested set.
    count = 0
    possible = list(combinations(range(5), 2))
    for mask in range(1 << len(possible)):
        adj = [set() for _ in range(5)]
        for bit, (u, v) in enumerate(possible):
            if mask >> bit & 1:
                adj[u].add(v)
                adj[v].add(u)
        for near_x in range(32):
            choices = {u: min((v for v in adj[u] if near_x >> v & 1), default=None)
                       for u in range(5)}
            for triple in combinations(range(5), 3):
                assert any(choices[u] != v and choices[v] != u
                           for u, v in combinations(triple, 2))
            count += 1
    return count


if __name__ == "__main__":
    counts = []
    for rows in range(1, 6):
        total = 0
        for cols in masks(rows):
            coverage(rows, cols)
            total += 1
        counts.append(total)
    print("Routing representatives by left size:", counts, flush=True)
    print("Conflict instances:", check_conflicts())

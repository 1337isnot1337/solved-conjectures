#!/usr/bin/env python3
"""Complete acyclic matching-prefix certificate for the small cut budgets."""

from itertools import combinations

FORBIDDEN = (4, 8, 16)
EXPECTED = {
    6: [1, 1, 2, 7, 31, 134, 442, 859, 721, 318, 39, 1, 0],
    7: [1, 1, 2, 7, 37, 234, 1427, 6706, 20874, 43414,
        59917, 26527, 690, 16, 1, 0],
}


def simple_path(adj, u, v, steps, visited):
    if u == v:
        return steps == 0
    if steps == 0:
        return False
    avail = adj[u] & ~visited
    while avail:
        bit = avail & -avail
        avail ^= bit
        w = bit.bit_length() - 1
        if simple_path(adj, w, v, steps - 1, visited | bit):
            return True
    return False


def census(cap, n):
    hist = [0] * (n + 1)
    witness = None
    slots, adj, trail = [], [], []

    def visit(k, deficit):
        nonlocal witness
        hist[k] += 1
        if k == n - 1:
            witness = tuple(trail)
        if k == n:
            return
        active = [i for i, s in enumerate(slots) if s]
        for size in range(max(0, deficit + 2 - cap), 3):
            for pred in combinations(active, size):
                if size == 2:
                    a, b = (2*j + 1 for j in pred)
                    if any(simple_path(adj, a, b, l - 2, 1 << a) for l in FORBIDDEN):
                        continue
                r, l = 2*k, 2*k+1
                adj.extend([1 << l, 1 << r])
                slots.append(2)
                trail.append(pred)
                for j in pred:
                    old_l = 2*j + 1
                    slots[j] -= 1
                    adj[r] |= 1 << old_l
                    adj[old_l] |= 1 << r
                visit(k + 1, deficit + 2 - size)
                for j in pred:
                    slots[j] += 1
                    adj[2*j+1] ^= 1 << r
                trail.pop()
                slots.pop()
                adj.pop()
                adj.pop()

    visit(0, 0)
    return hist, witness


def independent_audit(witness, cap):
    from collections import defaultdict
    graph = defaultdict(set)
    m = len(witness)
    assert 2*m - sum(map(len, witness)) == cap
    for j, pred in enumerate(witness):
        assert all(i < j for i in pred)
        for u, v in [(2*j, 2*j+1)] + [(2*i+1, 2*j) for i in pred]:
            graph[u].add(v)
            graph[v].add(u)
    assert max(map(len, graph.values())) <= 3
    assert len(graph) == 2*m

    def check(root, path, visited):
        x = path[-1]
        if len(path) in FORBIDDEN and root in graph[x]:
            raise AssertionError(path)
        if len(path) == max(FORBIDDEN):
            return
        for y in graph[x] - visited:
            if y > root:
                check(root, path + [y], visited | {y})

    for v in graph:
        check(v, [v], {v})


def main():
    for cap, expected in EXPECTED.items():
        observed, witness = census(cap, len(expected) - 1)
        assert observed == expected, (cap, observed, expected)
        assert witness is not None
        independent_audit(witness, cap)
        print(f"Deficit {cap}: {sum(observed)} prefixes; "
              f"max {len(witness)} blocks, none with {len(witness) + 1}")


if __name__ == "__main__":
    main()

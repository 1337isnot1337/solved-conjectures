"""Replay the boundary subset sums by enumerating native orientations, modulo 3."""

from functools import cache
from itertools import combinations, permutations, product


def reachable(edges, omit=None):
    seen = {0}
    while True:
        new = seen.copy()
        for e in edges:
            if e != omit and seen.intersection(e):
                new.update(e)
        if new == seen:
            return seen
        seen = new


@cache
def unit_sums(k):
    return {sum(word) % 3 for word in product((1, -1), repeat=k)}


@cache
def partial_sums(marked, unmarked, demand):
    return frozenset(x for x in unit_sums(marked) if (demand - x) % 3 in unit_sums(unmarked))


def verify(n, edges):
    sockets = tuple(5 - sum(v in e for e in edges) for v in range(n))
    bridge_sides = set()
    for e in edges:
        bank = reachable(edges, e)
        if len(bank) < n:
            bridge_sides.add(tuple(sockets[i] if i in bank else 0 for i in range(n)))
            bridge_sides.add(tuple(0 if i in bank else sockets[i] for i in range(n)))

    demands = set()
    for signs in product((1, -1), repeat=len(edges)):
        need = [0] * n
        for (i, j), s in zip(edges, signs):
            need[i] -= s
            need[j] += s
        demands.add(tuple(x % 3 for x in need))

    tested = 0
    for marked in product(*(range(s + 1) for s in sockets)):
        size = sum(marked)
        if size == 0 or size == sum(sockets):
            continue
        totals = set()
        for need in demands:
            values = {0}
            for v, s in enumerate(sockets):
                options = partial_sums(marked[v], s - marked[v], need[v])
                values = {(x + y) % 3 for x in values for y in options}
                if len(values) == 3:
                    break  # Every remaining local socket demand is feasible.
            totals.update(values)
            if len(totals) == 3:
                break
        full = min(size, sum(sockets) - size) >= 2 and marked not in bridge_sides
        assert totals == ({0, 1, 2} if full else {1, 2}), (edges, marked, totals)
        tested += 1
    return tested


def small_connected_subcubic_graphs():
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        seen = set()
        for b in range(1 << len(pairs)):
            edges = tuple(e for i, e in enumerate(pairs) if b & (1 << i))
            if edges in seen or len(reachable(edges)) != n:
                continue
            if any(sum(v in e for e in edges) > 3 for v in range(n)):
                continue
            for sigma in permutations(range(n)):
                seen.add(tuple(sorted(tuple(sorted((sigma[u], sigma[v]))) for u, v in edges)))
            yield n, edges


if __name__ == '__main__':
    graphs = list(small_connected_subcubic_graphs())
    profiles = sum(verify(n, edges) for n, edges in graphs)
    print(f'{profiles} proper socket-count profiles on {len(graphs)} simple connected subcubic graphs of orders one through five passed')

"""Reproduce the square toggles and cut bounds in the ordered-matching proof."""

from collections import defaultdict
from itertools import combinations, product
from random import Random


def connected_forest(adjacency):
    """List vertices in discovery order and remember parent edge labels."""
    order = []
    parents = {}
    for root in adjacency:
        if root in parents:
            continue
        parents[root] = None
        stack = [root]
        while stack:
            vertex = stack.pop()
            order.append(vertex)
            for neighbor, label in adjacency[vertex]:
                if neighbor not in parents:
                    parents[neighbor] = vertex, label
                    stack.append(neighbor)
    return order, parents


def check(size, shores, prefix=0, supplied_pairs=()):
    mask = (1 << size) - 1
    arity = len(shores)
    conflicts = {}
    for i, j in combinations(range(arity), 2):
        conflicts[i, j] = {
            (a, b)
            for a, b in product(range(2), repeat=2)
            if not ((shores[i] if a else mask ^ shores[i])
                    & (shores[j] if b else mask ^ shores[j]))
        }
    vertices = {
        v for v in range(1 << arity)
        if all(((v >> i & 1), (v >> j & 1)) not in excluded
               for (i, j), excluded in conflicts.items())
    }
    adjacency = {v: [] for v in vertices}
    for v in vertices:
        for q in range(arity):
            w = v ^ (1 << q)
            if w in vertices:
                adjacency[v].append((w, (min(v, w), q)))
    sites_at = defaultdict(list)
    locations = []
    for site in range(size):
        location = sum(((shore >> site) & 1) << q for q, shore in enumerate(shores))
        locations.append(location)
        sites_at[location].append(site)
    assert sites_at.keys() <= vertices
    odd = {v for v, sites in sites_at.items() if len(sites) % 2}
    selected = set()
    order, parents = connected_forest(adjacency)
    assert sum(parent is None for parent in parents.values()) == 1
    if supplied_pairs:
        for first, second in supplied_pairs:
            current, target = locations[first], locations[second]
            while current != target:
                following, edge = next((w, edge) for w, edge in adjacency[current]
                                       if (w ^ target).bit_count() < (current ^ target).bit_count())
                selected.symmetric_difference_update((edge,))
                current = following
    else:
        for v in reversed(order):
            if v in odd:
                w, edge = parents[v]
                selected.add(edge)
                odd.symmetric_difference_update((v, w))
        assert not odd

    budgets = []
    for q in range(arity):
        if q < prefix:
            budgets.append(sum(((shores[q] >> i) ^ (shores[q] >> j)) & 1 for i, j in supplied_pairs))
            continue
        coordinate = 1 << q
        carrier = {v: [] for v in vertices if not v & coordinate and (v ^ coordinate) in vertices}
        for v in carrier:
            for r in range(q + 1, arity):
                w = v ^ (1 << r)
                if w in carrier:
                    carrier[v].append((w, r))
        earlier = [r for r in range(q) if not conflicts[r, q]]
        cliques = sum(
            all(not conflicts[i, j] for i, j in combinations(subset, 2))
            for k in range(len(earlier) + 1) for subset in combinations(earlier, k)
        )
        order, parents = connected_forest(carrier)
        assert sum(parent is None for parent in parents.values()) == cliques
        for v in reversed(order):
            if parents[v] is None or (v, q) not in selected:
                continue
            w, r = parents[v]
            base = min(v, w)
            selected.symmetric_difference_update(((v, q), (w, q), (base, r), (base ^ coordinate, r)))
        budgets.append(cliques)
        assert sum(label == q for _, label in selected) <= cliques

    # Pair odd sites by a traversal of an Euler circuit through an auxiliary vertex.
    incidences = {v: [] for v in vertices | {-1}}
    for v, q in selected:
        w = v ^ (1 << q)
        incidences[v].append(w)
        incidences[w].append(v)
    matching = []
    for v, sites in sites_at.items():
        while len(sites) >= 2:
            matching.append((sites.pop(), sites.pop()))
        if sites:
            incidences[-1].append(v)
            incidences[v].append(-1)
    assert all(len(items) % 2 == 0 for items in incidences.values())
    while incidences[-1]:
        first = incidences[-1].pop()
        incidences[first].remove(-1)
        vertex = first
        while True:
            neighbor = incidences[vertex].pop()
            incidences[neighbor].remove(vertex)
            if neighbor == -1:
                matching.append((sites_at[first].pop(), sites_at[vertex].pop()))
                break
            vertex = neighbor
    assert sorted(v for pair in matching for v in pair) == list(range(size))
    for q, shore in enumerate(shores):
        crossings = sum(((shore >> i) ^ (shore >> j)) & 1 for i, j in matching)
        assert crossings <= budgets[q] and (crossings - shore.bit_count()) % 2 == 0


def main():
    exhaustive = 0
    for k in range(1, 8):
        for shores in combinations(range(1, 8), k):
            for order in (shores, tuple(reversed(shores))):
                check(4, order)
                exhaustive += 1
    rng = Random(375)
    random_checks = 0
    for size in (6, 8, 10, 12):
        for _ in range(160):
            shores = rng.sample(range(1, 1 << (size - 1)), rng.randrange(2, 10))
            check(size, shores)
            permutation = rng.sample(range(size), size)
            pairs = list(zip(permutation[::2], permutation[1::2]))
            check(size, shores, rng.randrange(1, len(shores)), pairs)
            random_checks += 1
    print(f"Verified {exhaustive} four-site split orders, {random_checks} larger orders, "
          f"and {random_checks} extensions of supplied matching bounds.")


if __name__ == "__main__":
    main()

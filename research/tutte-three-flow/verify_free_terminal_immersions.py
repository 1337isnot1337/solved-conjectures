"""Check free-edge terminal convolutions against direct physical orientations."""

from collections import Counter, defaultdict
from itertools import combinations


def classes(n, edges, selected, joined=()):
    labels = list(range(n))

    def merge(a, b):
        x, y = labels[a], labels[b]
        if x != y:
            for i in range(n):
                if labels[i] == y:
                    labels[i] = x

    for v in joined:
        merge(v, joined[0])
    for i, (a, b) in enumerate(edges):
        if selected >> i & 1:
            merge(a, b)
    return labels


def boundary(n, edges, mask):
    div = [0] * n
    for j, (a, b) in enumerate(edges):
        sign = 1 if mask >> j & 1 else -1
        div[a] += sign
        div[b] -= sign
    return tuple(d % 3 for d in div)


def top_terms(indicator):
    coefficients = indicator.copy()
    step = 1
    while step < len(coefficients):
        for start in range(0, len(coefficients), 2 * step):
            for i in range(start, start + step):
                a, b = coefficients[i], coefficients[i + step]
                coefficients[i] = (a + b) % 3
                coefficients[i + step] = (b - a) % 3
        step *= 2
    terms = [i for i, x in enumerate(coefficients) if x]
    degree = max(i.bit_count() for i in terms)
    return [i for i in terms if i.bit_count() == degree]


def terminal_paths(n, edges, free, terminals):
    adjacency = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        if free >> i & 1:
            adjacency[a].append((i, b, True))
            adjacency[b].append((i, a, False))
    paths = []
    for start in terminals:
        stack = [(start, {start}, 0, 0)]
        while stack:
            u, visited, used, positive = stack.pop()
            if u in terminals and u > start:
                paths.append((start, u, used, positive))
            for edge, v, forward in adjacency[u]:
                if v not in visited:
                    bit = 1 << edge
                    stack.append((v, visited | {v}, used | bit,
                                  positive | (bit if forward else 0)))
    return paths


def add(a, b, scale=1):
    return tuple((x + scale * y) % 3 for x, y in zip(a, b))


def check_family(terminals, free, routes, physical, tensor):
    used = sum(path[2] for path in routes)
    positive = sum(path[3] for path in routes)
    projected = [(terminals.index(a), terminals.index(b)) for a, b, _, _ in routes]
    base = boundary(len(terminals), projected, (1 << len(routes)) - 1)
    offsets = Counter(add(z, base, -1) for mask, z in physical.items()
                      if mask & used == positive)
    assert offsets.total() >= 1 << (free ^ used).bit_count()
    routed = Counter(boundary(len(terminals), projected, mask)
                     for mask in range(1 << len(routes)))
    lower = Counter()
    for gamma, count in offsets.items():
        for z, ways in routed.items():
            lower[add(gamma, z)] += count * ways
    assert lower <= tensor
    return len(routed) == 3 ** (len(terminals) - 1)


def check_case(n, edges, terminals, stats):
    all_edges = (1 << len(edges)) - 1
    physical = {}
    for mask in range(all_edges + 1):
        z = boundary(n, edges, mask)
        if all(not d for v, d in enumerate(z) if v not in terminals):
            physical[mask] = tuple(z[v] for v in terminals)
    if not physical:
        stats['empty sections'] += 1
        return
    tensor = Counter(physical.values())
    terms = top_terms([int(mask in physical) for mask in range(all_edges + 1)])
    stats['realized sections'] += 1
    for reserve in terms:
        free = all_edges ^ reserve
        fiber_signs = defaultdict(int)
        for mask in physical:
            negative_count = (reserve & ~mask).bit_count()
            fiber_signs[mask & free] += (-1) ** negative_count
        residues = {count % 3 for count in fiber_signs.values()}
        assert len(fiber_signs) == 1 << free.bit_count()
        assert len(residues) == 1 and 0 not in residues
        reserve_part = reserve
        while True:
            parts = (reserve_part, reserve ^ reserve_part)
            if all(len(set(classes(n, edges, part, terminals))) + part.bit_count()
                   == n - len(terminals) + 1 for part in parts):
                break
            assert reserve_part
            reserve_part = (reserve_part - 1) & reserve
        groups = Counter(classes(n, edges, free)[v] for v in terminals)
        assert len(tensor) >= 2 ** sum(t // 2 for t in groups.values())
        paths = terminal_paths(n, edges, free, terminals)
        stats['free sets'] += 1
        # All disjoint families up to three paths, plus the doubled spanning
        # path on the four-wire fixture through the same recursive search.
        depth = 4 if len(edges) <= 6 else 3

        def visit(start, used, family):
            full = check_family(terminals, free, family, physical, tensor)
            stats['routed families'] += 1
            if full:
                assert len(tensor) == 3 ** (len(terminals) - 1)
                stats['full routed factors'] += 1
            if len(family) < depth:
                for i in range(start, len(paths)):
                    route = paths[i]
                    if route[2] & used == 0:
                        visit(i + 1, used | route[2], family + [route])

        visit(0, 0, [])


def check_dense_bound(stats):
    # K6 meets the hypotheses used to derive TI4 (including the four-cut
    # count and nonempty quotient sections) and is transitive on t-subsets.
    n = 6
    edges = list(combinations(range(n), 2))
    all_edges = (1 << len(edges)) - 1
    physical_bounds = [boundary(n, edges, mask) for mask in range(all_edges + 1)]
    for t in range(2, n + 1):
        terminals = tuple(range(t))
        indicator = [int(not any(z[t:])) for z in physical_bounds]
        reserve = top_terms(indicator)[0]
        free = all_edges ^ reserve
        labels = classes(n, edges, free)
        limit = max(1, (4 * (n - t) + 4) // 5)
        assert len(set(labels)) <= limit
        groups = Counter(labels[v] for v in terminals)
        pairs = sum(k // 2 for k in groups.values())
        guarantee = max(0, (t - limit + 1) // 2)
        assert pairs >= guarantee
        stats['dense quintic sections'] += 1


def main():
    fixtures = [
        (4, list(combinations(range(4), 2))),
        (4, [(0, 3), (1, 3), (2, 3)]),
        (4, [(0, 1), (0, 1), (1, 2), (1, 2), (2, 3), (2, 3)]),
        (4, [(0, 1), (1, 2), (2, 3), (3, 0), (1, 1)]),
        (5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]),
        (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (2, 4)]),
    ]
    stats = Counter()
    for n, edges in fixtures:
        for k in range(2, min(4, n) + 1):
            for terminals in combinations(range(n), k):
                check_case(n, edges, terminals, stats)
    check_dense_bound(stats)
    assert stats['full routed factors'] and stats['empty sections']
    for key, count in stats.items():
        print(f'{key}: {count:,}')


if __name__ == '__main__':
    main()

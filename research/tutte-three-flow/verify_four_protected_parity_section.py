"""Compare native cut widths, orientations and bridgeless complete splittings."""

from collections import Counter
from itertools import combinations, product


def matchings(sites):
    if not sites:
        yield []
    for i in range(1, len(sites)):
        for tail in matchings(sites[1:i] + sites[i + 1:]):
            yield [(sites[0], sites[i]), *tail]


def forest_tree(n, edges):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    queue = [0]
    parents = {0: None}
    for u in queue:
        for v, edge in adj[u]:
            if v not in parents:
                parents[v] = (u, edge)
                queue.append(v)
    return queue, parents


def bridgeless(n, edges):
    queue, parents = forest_tree(n, edges)
    if len(queue) != n:
        return False
    for u in queue[1:]:
        edge = parents[u][1]
        if len(forest_tree(n, edges[:edge] + edges[edge+1:])[0]) != n:
            return False
    return True


def extreme_sets(n, edges):
    """Enumerate all parity-compatible native rows by freely orienting the cotree."""
    queue, parents = forest_tree(n, edges)
    assert len(queue) == n
    cotree = set(range(len(edges))) - {parents[u][1] for u in queue[1:]}
    degrees = Counter(v for edge in edges for v in edge)
    parity = [1 if u < 8 else (degrees[u] // 2) % 2 for u in range(n)]
    result = set()
    for choices in product((0, 1), repeat=len(cotree)):
        indegree = Counter(edges[i][bit] for i, bit in zip(cotree, choices))
        for u in reversed(queue[1:]):
            parent, _ = parents[u]
            head = parent if indegree[u] % 2 == parity[u] else u
            indegree[head] += 1
        assert indegree[0] % 2 == parity[0]
        if all(2 * indegree[u] == degrees[u] for u in range(8, n)):
            result.add(frozenset(u for u in range(8) if indegree[u] == 3))
    return result


def width(edges, side):
    return sum((u in side) != (v in side) for u, v in edges)


def all_residuals(n, edges):
    incidence = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        assert u != v
        incidence[u].append(i)
        incidence[v].append(i)
    for pairing in product(*(list(matchings(incidence[u])) for u in range(8, n))):
        through = {}
        for u, pairs in enumerate(pairing, 8):
            for a, b in pairs:
                through[u, a] = b
                through[u, b] = a
        residual = []
        used = set()
        for start in range(8):
            for first in incidence[start]:
                if first in used:
                    continue
                u, edge = start, first
                while True:
                    assert edge not in used
                    used.add(edge)
                    a, b = edges[edge]
                    u = b if u == a else a
                    if u < 8:
                        break
                    edge = through[u, edge]
                residual.append((start, u))
        yield residual


def compare(n, edges, check_splittings=False):
    sinks = extreme_sets(n, edges)
    assert sinks and all(len(pair) == 2 for pair in sinks)
    residuals = []
    if check_splittings:
        residuals = [h for h in all_residuals(n, edges) if bridgeless(8, h)]
        assert residuals
    negatives = 0
    for chosen in combinations(range(8), 4):
        protected = set(chosen)
        minimum = min(width(edges, protected | {u + 8 for u, b in enumerate(bits) if b})
                      for bits in product((0, 1), repeat=n-8))
        if residuals:
            assert max(width(h, protected) for h in residuals) == minimum
        feasible = any(protected.isdisjoint(extreme) for extreme in sinks)
        assert minimum % 2 == 0 and feasible == (minimum >= 4)
        negatives += not feasible
    return negatives


def circuit_factors(n, least=2):
    if n == 0:
        yield ()
    for length in range(least, n + 1):
        for tail in circuit_factors(n - length, length):
            yield (length,) + tail


def verify_cubics():
    # Petersen's perfect-matching theorem gives a spanning circuit factor in
    # every bridgeless cubic multigraph. Choose cyclic coordinates on it.
    reports = Counter()
    for lengths in circuit_factors(8):
        starts = 0
        base = []
        for length in lengths:
            base.extend((starts + i, starts + (i+1) % length) for i in range(length))
            starts += length
        for matching in matchings(tuple(range(8))):
            edges = base + matching
            if not bridgeless(8, edges):
                continue
            reports['graphs'] += 1
            reports['failures'] += compare(8, edges)
    return reports


def verify_even_sections():
    k4 = list(combinations(range(4), 2))
    near = [edge for edge in k4 if edge != (0, 1)]
    two_cut = near + [(u+4, v+4) for u, v in near] + [(0, 4), (1, 5)]
    cube = [(u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < (u ^ bit)]
    reports = Counter()
    for edges in (two_cut, cube):
        for grouped in (((0, 1),), ((0, 3), (1, 8)), ((0, 5), (2, 10), (3, 9))):
            changed = set(i for pair in grouped for i in pair)
            native = [edge for i, edge in enumerate(edges) if i not in changed]
            for v, pair in enumerate(grouped, 8):
                native.extend((u, v) for i in pair for u in edges[i])
            n = 8 + len(grouped)
            assert bridgeless(n, native)
            reports['sections'] += 1
            reports['failures'] += compare(n, native, True)
    assert reports['failures'] > 0
    return reports


if __name__ == '__main__':
    cubics = verify_cubics()
    even = verify_even_sections()
    print(f"{cubics['graphs']} circuit-factor representatives, {cubics['graphs'] * 70}"
          f" protected sets, {cubics['failures']} exact two-cut failures.")
    print(f"{even['sections']} unsplit even-site sections, {even['sections'] * 70}"
          f" native capacity/pairing/orientation comparisons, {even['failures']} failures.")

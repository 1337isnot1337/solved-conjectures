"""Check the zero-set kernel against direct enumeration of physical F5 flows."""

from collections import defaultdict, deque
from heapq import heappop, heappush
from itertools import combinations, product

from verify_magnitude_cut_matchings import graph_data


def physical_supports(edges):
    adjacency, parent, order, chords, _ = graph_data(edges)
    n = len(adjacency)
    supports = defaultdict(set)
    odd = (0, 1, -3, 3, -1)
    for values in product(range(5), repeat=len(chords)):
        currents = [0] * len(edges)
        boundary = [0] * n
        for e, value in zip(chords, values):
            u, v = edges[e]
            currents[e] = value
            boundary[u] += value
            boundary[v] -= value
        for v in reversed(order[1:]):
            u, e = parent[v]
            currents[e] = (boundary[v] if edges[e][1] == v else -boundary[v]) % 5
            boundary[u] += boundary[v]
        zeros = [e for e, value in enumerate(currents) if not value]
        mask = sum(1 << e for e in zeros)
        signs = [0] * n
        for (u, v), value in zip(edges, currents):
            signs[u] += odd[value]
            signs[v] -= odd[value]
        for replacements in product((-5, 5), repeat=len(zeros)):
            lifted = signs.copy()
            for e, value in zip(zeros, replacements):
                u, v = edges[e]
                lifted[u] += value
                lifted[v] -= value
            if all(abs(value) == 5 for value in lifted):
                positive = sum(1 << v for v, value in enumerate(lifted) if value > 0)
                supports[positive].add(mask)
    return supports


def residual_distances(edges, signs):
    n = len(signs)
    source, sink = n, n + 1
    capacities = [[0] * (n + 2) for _ in range(n + 2)]
    demands = [5 * sign for sign in signs]
    for u, v in edges:
        capacities[u][v] += 3
        demands[u] += 3
        demands[v] -= 3
    for v, b in enumerate(demands):
        assert b % 2 == 0
        if b > 0:
            capacities[source][v] = b // 2
        else:
            capacities[v][sink] = -b // 2

    while True:
        queue = deque([source])
        predecessor = {source: None}
        while queue and sink not in predecessor:
            u = queue.popleft()
            for v, c in enumerate(capacities[u]):
                if c and v not in predecessor:
                    predecessor[v] = u
                    queue.append(v)
        if sink not in predecessor:
            break
        v = sink
        while v != source:
            u = predecessor[v]
            capacities[u][v] -= 1
            capacities[v][u] += 1
            v = u

    reachable = []
    for start in range(n + 2):
        queue = [start]
        visited = {start}
        for u in queue:
            for v, c in enumerate(capacities[u]):
                if c and v not in visited:
                    visited.add(v)
                    queue.append(v)
        reachable.append(visited)
    return sum(capacities[source]), reachable


def kernel_cost(edges, weights, permitted, reachable):
    source, sink = len(reachable) - 2, len(reachable) - 1
    terminals = {source, sink}
    arcs = defaultdict(list)
    for e, (u, v) in enumerate(edges):
        if permitted & (1 << e):
            terminals.update((u, v))
            arcs[u].append((v, weights[e]))
            arcs[v].append((u, weights[e]))
    for u in terminals:
        arcs[u].extend((v, 0) for v in reachable[u] & terminals if v != u)
    queue = [(0, source)]
    visited = set()
    while queue:
        distance, u = heappop(queue)
        if u == sink:
            return distance
        if u not in visited:
            visited.add(u)
            for v, toll in arcs[u]:
                heappush(queue, (distance + toll, v))
    return float("inf")


def validate(edges):
    supports = physical_supports(edges)
    n = max(max(edge) for edge in edges) + 1
    full = (1 << n) - 1
    m = len(edges)
    weights = tuple(e % 3 + 1 for e in range(m))
    widths = [sum(((shore >> u) ^ (shore >> v)) & 1 for u, v in edges)
              for shore in range(1 << n)]
    tests = singles = deficient = bisections = 0
    for positive_vertices in combinations(range(n), n // 2):
        bisections += 1
        positive = sum(1 << v for v in positive_vertices)
        signs = [1 if (positive >> v) & 1 else -1 for v in range(n)]
        masks = supports[positive]
        costs = {mask: sum(w for e, w in enumerate(weights) if mask & (1 << e))
                 for mask in masks}
        deficits = [5 * (2 * (shore & positive).bit_count() - shore.bit_count()) - 3 * width
                    for shore, width in enumerate(widths)]
        deficiency, reachable = residual_distances(edges, signs)
        assert 2 * deficiency == max(deficits)
        if n <= 4:
            best = -1
            limit = (n - 1) * max(weights)
            for price in product(range(limit + 1), repeat=n):
                if min(price):
                    continue
                lhs = 5 * sum(sign * p for sign, p in zip(signs, price))
                for e, (u, v) in enumerate(edges):
                    step = abs(price[u] - price[v])
                    lhs -= 3 * step + 2 * max(0, step - weights[e])
                best = max(best, lhs)
            assert best == 2 * min(costs.values())
        if deficiency != 1:
            continue
        deficient += 1
        left = right = full
        for shore, d in enumerate(deficits):
            if d == 2:
                left &= shore
                right &= full ^ shore
        assert left == sum(1 << v for v in reachable[n] if v < n)
        assert right == sum(1 << v for v in range(n) if n + 1 in reachable[v])
        interface = {e for e, (u, v) in enumerate(edges)
                     if ((left >> u) & (right >> v) | (left >> v) & (right >> u)) & 1}
        assert interface == {e for e in range(m) if 1 << e in masks}
        singles += len(interface)
        bank = list(range(m)) if n <= 8 else list(range(6)) + [m - 1]
        trials = {sum(1 << e for e in subset)
                  for count in range(len(bank) + 1) for subset in combinations(bank, count)}
        trials.update(1 << e for e in range(m))
        for allowed in trials:
            physical = min((c for mask, c in costs.items() if not mask & ~allowed),
                           default=float("inf"))
            assert physical == kernel_cost(edges, weights, allowed, reachable)
            tests += 1
    return bisections, deficient, singles, tests


def series_example(cells):
    signs = [1 if v.bit_count() <= 1 else -1 for v in range(8)]
    edges = [(u, u ^ bit) for u in range(8) for bit in (1, 2, 4)
             if u < (u ^ bit) and (u, u ^ bit) != (1, 3)]
    seams = []
    left = 1
    for i in range(cells):
        u, v, x, y = range(8 + 4 * i, 12 + 4 * i)
        seams.append(len(edges))
        edges.append((left, u))
        edges.extend(((u, x), (u, y), (v, x), (v, y), (x, y)))
        signs.extend((-1, 1, 1, -1))
        left = v
    seams.append(len(edges))
    edges.append((left, 3))
    allowed = sum(1 << e for e in seams)
    tolls = [1] * len(edges)
    deficiency, reachable = residual_distances(edges, signs)
    assert deficiency == 1
    assert kernel_cost(edges, tolls, allowed, reachable) == cells + 1
    assert all(kernel_cost(edges, tolls, allowed ^ (1 << e), reachable) == float("inf")
               for e in seams)
    positive_cap = {0, 1, 2, 4}
    for i, seam in enumerate(seams):
        shore = positive_cap | set(range(8, 8 + 4 * i))
        crossing = {e for e, (u, v) in enumerate(edges) if (u in shore) != (v in shore)}
        assert len(crossing) == 6
        assert crossing.intersection(seams) == {seam}
        assert 5 * sum(signs[v] for v in shore) - 3 * len(crossing) == 2
    for t, values in ((3, (-3, 1, -1, 3, 1)), (5, (-3, 3, -3, 3, -1))):
        a, b, c, d, f = values
        assert [-t + a + b, t + c + d, -a - c + f, -b - d - f] == [-5, 5, 5, -5]


def main():
    tetrahedron = list(combinations(range(4), 2))
    cube = [(u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < (u ^ bit)]
    split = [(u, v) for u, v in tetrahedron if (u, v) != (0, 1)] + [(0, 4), (1, 4)]
    bridge = split + [(u + 5, v + 5) for u, v in split] + [(4, 9)]
    examples = {"triple edge": [(0, 1)] * 3, "tetrahedron": tetrahedron,
                "doubled four-cycle": [(0, 1), (0, 1), (2, 3), (2, 3), (0, 2), (1, 3)],
                "cube": cube, "two subdivided tetrahedra with a bridge": bridge}
    for name, edges in examples.items():
        print(name, validate(edges))
    for cells in range(1, 17):
        series_example(cells)
    print("Series examples passed for 1 through 16 cells")


if __name__ == "__main__":
    main()

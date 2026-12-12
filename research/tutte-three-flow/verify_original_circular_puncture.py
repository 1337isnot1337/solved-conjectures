"""Replay puncture thresholds and the two directed lifts of physical (7,2)-flows."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product


def divergence(n, edges, values):
    result = [0] * n
    for (u, v), value in zip(edges, values):
        result[u] += value
        result[v] -= value
    return tuple(result)


def signed_edges(edges, signs):
    return [(u, v) if sign > 0 else (v, u) for (u, v), sign in zip(edges, signs)]


def modular_flows(n, edges, modulus, alphabet):
    """Enumerate cotree values and complete the tree from leaves to root."""
    neighbors = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        neighbors[u].append((v, i))
        neighbors[v].append((u, i))
    order, seen, tree = [0], {0}, []
    for u in order:
        for v, i in neighbors[u]:
            if v not in seen:
                seen.add(v)
                order.append(v)
                tree.append((v, u, i))
    assert len(order) == n
    tree_edges = {i for _, _, i in tree}
    chords = [i for i in range(len(edges)) if i not in tree_edges]
    representatives = {value % modulus: value for value in alphabet}
    for choices in product(alphabet, repeat=len(chords)):
        values = [0] * len(edges)
        for i, value in zip(chords, choices):
            values[i] = value
        balance = list(divergence(n, edges, values))
        for v, u, i in reversed(tree):
            required = -balance[v] if edges[i][0] == v else balance[v]
            if required % modulus not in representatives:
                break
            values[i] = representatives[required % modulus]
            balance[u] += balance[v]
        else:
            assert all(x % modulus == 0 for x in divergence(n, edges, values))
            yield values


class Network:
    def __init__(self, n):
        self.graph = [[] for _ in range(n)]

    def arc(self, u, v, capacity):
        forward = [v, len(self.graph[v]), capacity]
        backward = [u, len(self.graph[u]), 0]
        self.graph[u].append(forward)
        self.graph[v].append(backward)
        return backward

    def maximum(self, source, sink):
        total = 0
        while True:
            previous = {source: None}
            search = deque([source])
            while search and sink not in previous:
                u = search.popleft()
                for arc in self.graph[u]:
                    v, _, capacity = arc
                    if capacity and v not in previous:
                        previous[v] = (u, arc)
                        search.append(v)
            if sink not in previous:
                return total
            path = []
            v = sink
            while v != source:
                u, arc = previous[v]
                path.append(arc)
                v = u
            amount = min(arc[2] for arc in path)
            total += amount
            for arc in path:
                v, reverse, _ = arc
                arc[2] -= amount
                self.graph[v][reverse][2] += amount


def bounded(n, edges, target, lower, upper):
    residual = Network(n + 2)
    used = [residual.arc(u, v, upper - lower) for u, v in edges]
    base = divergence(n, edges, [lower] * len(edges))
    supply = 0
    for v, (need, have) in enumerate(zip(target, base)):
        difference = need - have
        if difference > 0:
            residual.arc(n, v, difference)
            supply += difference
        elif difference < 0:
            residual.arc(v, n + 1, -difference)
    assert sum(target) == 0
    if residual.maximum(n, n + 1) != supply:
        return None
    values = [lower + arc[2] for arc in used]
    assert divergence(n, edges, values) == tuple(target)
    return values


def circular_lift(n, edges, b, p, q):
    reference = divergence(n, edges, [1] * len(edges))
    target = [(r - z) // 2 for r, z in zip(reference, b)]
    flips = bounded(n, edges, target, 0, 1)
    assert flips is not None
    directed = signed_edges(edges, [1 - 2 * x for x in flips])
    assert divergence(n, directed, [1] * len(edges)) == b
    values = bounded(n, directed, [0] * n, q, p - q)
    assert values is not None
    return tuple((1 - 2 * x) * f % p for x, f in zip(flips, values))


def physical_cuts(n, edges):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)

    def connected(sites):
        found = {min(sites)}
        queue = list(found)
        for u in queue:
            for v in (neighbors[u] & sites) - found:
                found.add(v)
                queue.append(v)
        return found == sites

    sites = set(range(n))
    cuts = []
    for mask in range(1, (1 << n) - 1, 2):
        shore = {v for v in sites if mask >> v & 1}
        width = sum((u in shore) != (v in shore) for u, v in edges)
        cuts.append((shore, width, connected(shore) and connected(sites - shore)))
    return cuts


def puncture_tests(n, edges, stats):
    cuts = physical_cuts(n, edges)
    cache, seen_residues = {}, {}
    for i, (u, v) in enumerate(edges):
        other = edges[:i] + edges[i + 1:]
        for flow in modular_flows(n, other, 3, (-1, 1)):
            directed = signed_edges(other, flow)
            a = [x // 3 for x in divergence(n, other, flow)]
            for sign in (-1, 1):
                b = a.copy()
                b[u] += sign
                b[v] -= sign
                b = tuple(b)
                if b not in cache:
                    ratios = [(abs(sum(b[z] for z in shore)), width, bond)
                              for shore, width, bond in cuts]
                    failing = [width for numerator, width, bond in ratios
                               if bond and 3 * numerator > width]
                    minimum = min(failing, default=0)
                    if minimum:
                        j, residue = divmod(minimum - 1, 3)
                        assert j >= 1 and residue == 0
                        p, q = 3 * j + 1, j
                        ratio = max(Fraction(s, c) for s, c, _ in ratios)
                        assert Fraction(2, 1 - ratio) == Fraction(p, q)
                    else:
                        p, q = 3, 1
                        assert all(3 * s <= c for s, c, _ in ratios)
                    residues = circular_lift(n, edges, b, p, q)
                    assert seen_residues.setdefault((p, residues), b) == b
                    cache[b] = minimum
                minimum = cache[b]
                network = Network(n)
                for tail, head in directed:
                    network.arc(tail, head, 1)
                    network.arc(head, tail, len(edges) + 1)
                source, sink = (u, v) if sign == 1 else (v, u)
                cost = network.maximum(source, sink)
                assert minimum == (1 + cost if cost <= len(edges) else 0)
                stats[minimum] += 1
    return len(cache)


def seven_tests(n, edges, stats, flows=None):
    cuts = physical_cuts(n, edges)
    if flows is None:
        flows = modular_flows(n, edges, 7, (-3, -2, 2, 3))
    for flow in flows:
        assert all(x % 7 == 0 for x in divergence(n, edges, flow))
        directed = signed_edges(edges, flow)
        colors = [[arc for arc, x in zip(directed, flow) if abs(x) == weight]
                  for weight in (2, 3)]
        p_arcs, q_arcs = colors
        a, b = [divergence(n, arcs, [1] * len(arcs)) for arcs in colors]
        assert all((x - 2 * y) % 7 == 0 for x, y in zip(a, b))
        gamma = [(x - 2 * y) // 7 for x, y in zip(a, b)]
        x = bounded(n, p_arcs, [2 * z for z in gamma], 0, 1)
        y = bounded(n, q_arcs, [-z for z in gamma], 0, 1)
        failures = [set(), set()]
        for index, (shore, _, bond) in enumerate(cuts):
            if not bond:
                continue
            counts = [(sum(u in shore and v not in shore for u, v in arcs),
                       sum(v in shore and u not in shore for u, v in arcs))
                      for arcs in colors]
            (po, pi), (qo, qi) = counts
            for _ in range(2):
                if 4 * (qi - qo) >= 5 * po + 2 * pi + 7:
                    failures[0].add(index)
                    assert po + pi < 2 * (qo + qi)
                if pi - po >= 5 * qo + 2 * qi + 7:
                    failures[1].add(index)
                    assert po + pi > 2 * (qo + qi)
                po, pi, qo, qi = pi, po, qi, qo
        assert (x is None) == bool(failures[0])
        assert (y is None) == bool(failures[1])
        assert failures[0].isdisjoint(failures[1])
        for values in ([2 - 7 * z for z in x] + [-4] * len(q_arcs) if x is not None else [],
                       [-1] * len(p_arcs) + [2 - 7 * z for z in y] if y is not None else []):
            if values:
                assert all(z % 3 for z in values)
                assert not any(divergence(n, p_arcs + q_arcs, values))
        stats[(x is not None, y is not None)] += 1


def main():
    fixtures = [(2, [(0, 1)] * degree) for degree in (4, 5, 7, 10)]
    fixtures.extend((n, list(combinations(range(n), 2))) for n in (4, 6))
    fixtures.append((6, [(i, j) for i in range(3) for j in range(3, 6)]))
    for side in (3, 4, 5):
        edges = [(layer * side + i, layer * side + (i + 1) % side)
                 for layer in (0, 1) for i in range(side)]
        fixtures.append((2 * side, edges + [(i, i + side) for i in range(side)]))
    thresholds, tests = Counter(), Counter()
    distinct = sum(puncture_tests(n, edges, thresholds) for n, edges in fixtures)
    for n, edges in fixtures:
        if len(edges) - n + 1 <= 6:
            seven_tests(n, edges, tests)
    # Join two dipoles at one site.  Their independent color obstructions coexist.
    joined = [(0, 1)] * 4 + [(1, 2)] * 7
    seven_tests(3, joined, tests, flows=[[2, -3, -3, -3] + [-2] * 7])
    assert set(thresholds) >= {0, 4, 7, 10}
    assert len(tests) == 4
    print(f'{len(fixtures)} puncture graphs, {sum(thresholds.values())} puncture completions, '
          f'{distinct} graph/divergence sectors; minimum failed bond widths {dict(sorted(thresholds.items()))}')
    print(f'{sum(tests.values())} physical (7,2)-flows; P,Q lift feasibility {dict(sorted(tests.items()))}')


if __name__ == '__main__':
    main()

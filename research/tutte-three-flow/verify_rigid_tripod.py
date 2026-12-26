"""Check the two private-edge tensor reduction by enumerating physical orientations."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from verify_paired_puncture_flows import flows


def add(left, right):
    return tuple((a + b) % 3 for a, b in zip(left, right))


def neg(row):
    return tuple(-a % 3 for a in row)


def convolve(first, second):
    result = Counter()
    for a, m in first.items():
        for b, n in second.items():
            result[add(a, b)] += m * n
    return result


@cache
def tensor(n, edges, terminals):
    result = Counter()
    internal = set(range(n)) - set(terminals)
    for currents in product((1, -1), repeat=len(edges)):
        div = [0] * n
        for (u, v), x in zip(edges, currents):
            div[u] += x
            div[v] -= x
        if all(div[u] % 3 == 0 for u in internal):
            result[tuple(div[u] % 3 for u in terminals)] += 1
    return result


def pieces(edges, terminals):
    incident = defaultdict(set)
    for i, (u, v) in enumerate(edges):
        for x in (u, v):
            if x not in terminals:
                incident[x].add(i)
    remaining = set(range(len(edges)))
    while remaining:
        group = {remaining.pop()}
        stack = list(group)
        while stack:
            for x in edges[stack.pop()]:
                found = incident[x] & remaining
                remaining -= found
                group.update(found)
                stack.extend(found)
        yield tuple(edges[i] for i in sorted(group))


def check_graph(n, edges):
    all_edges = (1 << len(edges)) - 1
    private = defaultdict(list)
    physically_flowable = False
    for values, support in flows(n, edges):
        missing = all_edges ^ support
        if missing == 0:
            physically_flowable = True
        elif missing.bit_count() == 1:
            private[missing.bit_length() - 1].append(values)
    stats = Counter()
    for e, g in combinations(sorted(private), 2):
        common = set(edges[e]) & set(edges[g])
        if len(common) != 1:
            continue
        v, = common
        u, = set(edges[e]) - common
        w, = set(edges[g]) - common
        terminals = (u, v, w)
        marks = tensor(n, (edges[e], edges[g]), terminals)
        seen = set()
        for f, h in product(private[e], private[g]):
            stats['private pairs'] += 1
            equal = tuple(edge for i, edge in enumerate(edges) if i not in (e, g) and f[i] == h[i])
            opposite = tuple(edge for i, edge in enumerate(edges) if i not in (e, g) and f[i] != h[i])
            colors = tuple(sorted((equal, opposite)))
            if colors in seen:
                continue
            seen.add(colors)
            color_tensors = [tensor(n, color, terminals) for color in colors]
            combination = convolve(*color_tensors)
            solutions = convolve(combination, marks)[(0, 0, 0)]
            if any(len(t) > 2 for t in color_tensors):
                assert solutions > 0 and physically_flowable
                stats['repairs'] += 1
                continue
            assert solutions == 0
            stars = Counter({(1, 1, 1): 1, (2, 2, 2): 1})
            wires = Counter({(1, 0, 2): 1, (2, 0, 1): 1})
            ideal = convolve(stars, wires)
            scale = 1
            for color, t in zip(colors, color_tensors):
                assert t.keys() in (stars.keys(), wires.keys())
                x = next(iter(t))
                assert t[x] == t[neg(x)]
                scale *= t[x]
                active = 0
                for component in pieces(color, terminals):
                    part = tensor(n, component, terminals)
                    if set(part) == {(0, 0, 0)}:
                        stats['neutral pieces'] += 1
                    else:
                        assert part.keys() == t.keys()
                        active += 1
                assert active == 1
            assert combination == Counter({x: scale * m for x, m in ideal.items()})
            stats['rigid decompositions'] += 1
            stats['repair missed by split'] += physically_flowable
    return stats


def check_span():
    # Euler-oriented terminal identifications have a strict constant 3/2 flow.
    examples = [((0, 3), (3, 1), (1, 4), (4, 2)),
                ((0, 3), (1, 3), (2, 3), (3, 4)),
                ((0, 1), (2, 3)), ((0, 1), (1, 2), (2, 0))]
    terminal_lists = [(0, 1, 2), (0, 1, 2, 4), (0, 1, 2, 3), (0, 1, 2)]
    for edges, terminals in zip(examples, terminal_lists):
        rows = tensor(5, edges, terminals)
        base = next(iter(rows))
        zero = (0,) * len(terminals)
        span = {zero}
        for x in rows:
            diff = add(x, neg(base))
            span |= {add(y, step) for y in span for step in (diff, neg(diff))}
        expected = {zero}
        for component in components_of_graph(edges):
            sites = [i for i, v in enumerate(terminals) if v in component]
            for i in sites[1:]:
                d = tuple((int(j == i) - int(j == sites[0])) % 3 for j in range(len(terminals)))
                expected |= {add(y, step) for y in expected for step in (d, neg(d))}
        assert span == expected
    return len(examples)


def components_of_graph(edges):
    for group in pieces(edges, ()):
        yield {v for edge in group for v in edge}


def check_forest(n, edges, forest, red, expected):
    sites = tuple(range(n))
    k = len(forest)
    tree = tuple(edges[i] for i in forest)
    zero = (0,) * n
    shifts = {}
    for word in product(range(3), repeat=k):
        shift = [0] * n
        for (u, v), x in zip(tree, word):
            shift[u] += x
            shift[v] -= x
        shifts[tuple(x % 3 for x in shift)] = word
    assert len(shifts) == 3 ** k
    components = list(components_of_graph(tree))
    fixed = set().union(*components)

    def fibers(indices):
        result = defaultdict(Counter)
        for row, multiplicity in tensor(n, tuple(edges[i] for i in indices), sites).items():
            origin = list(row)
            for v in fixed:
                origin[v] = 0
            for component in components:
                origin[min(component)] = sum(row[v] for v in component) % 3
            key = tuple(origin)
            word = shifts[add(row, neg(key))]
            result[key][word] = multiplicity
        return result

    blue = sorted(set(range(len(edges))) - set(forest) - set(red))
    counts = [fibers(red), fibers(blue)]
    stats = Counter()
    physical_count = 0
    dimension = 3 ** k
    for coset in counts[0].keys() & counts[1].keys():
        first, second = (f[coset] for f in counts)
        total = sum(m * n for x, m in first.items() for y, n in second.items()
                    if all(a != b for a, b in zip(x, y)))
        if total == 0:
            assert len(first) * len(second) <= dimension ** 2 // 9
            factors = [dimension * sum(m * m for m in d.values()) - sum(d.values()) ** 2
                       for d in (first, second)]
            assert factors[0] * factors[1] >= 4 * (sum(first.values()) * sum(second.values())) ** 2
            if len(first) * len(second) == dimension ** 2 // 9:
                assert first.keys() == second.keys()
                assert any(len({x[i] for x in first}) == 1 for i in range(k))
                stats['extremal fibers'] += 1
        for i in range(k):
            for ids, support in ((red, first), (blue, second)):
                crosses = False
                for j in ids:
                    oriented = list(zero)
                    u, v = edges[j]
                    oriented[u], oriented[v] = 1, 2
                    path = shifts.get(tuple(oriented))
                    if path is not None and path[i] != 0:
                        crosses = True
                        break
                if crosses:
                    assert max(Counter(x[i] for x in support).values()) * 2 <= len(support)
                    stats['chord injections'] += 1
        physical_count += total
        stats['shared fibers'] += 1
    assert physical_count == expected
    stats['forest tests'] += 1
    return stats


if __name__ == '__main__':
    k4 = tuple(combinations(range(4), 2))
    wheel = tuple((i, (i + 1) % 5) for i in range(5)) + tuple((i, 5) for i in range(5))
    prism = ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5))
    exchange = ((0, 1), (1, 2), (0, 3), (3, 2), (0, 3), (1, 3), (2, 3))
    graphs = [(4, exchange), (4, k4), (6, wheel), (6, prism), (6, k4 + ((0, 4), (4, 5), (5, 0))),
              (4, k4 + ((0, 1),)), (5, tuple(combinations(range(5), 2)))]
    total = Counter()
    for n, graph in graphs:
        total.update(check_graph(n, graph))
    assert total['repair missed by split'] > 0
    for n, graph in graphs:
        direct = tensor(n, graph, tuple(range(n)))[(0,) * n]
        for k in (1, 2, 3):
            for forest in combinations(range(min(5, len(graph))), k):
                tree = tuple(graph[i] for i in forest)
                if sum(len(c) - 1 for c in components_of_graph(tree)) != k:
                    continue
                rest = [i for i in range(len(graph)) if i not in forest]
                for red in (rest[::2], rest[1:3]):
                    total.update(check_forest(n, graph, forest, red, direct))
    sharp = ((0, 1),) + ((0, 2),) * 5 + ((0, 3),) * 5
    sharp_stats = check_forest(4, sharp, (0, 1, 6), (2, 3, 7, 8), 0)
    assert sharp_stats['extremal fibers'] == 1
    total.update(sharp_stats)
    assert all(total[key] > 0 for key in ('repairs', 'neutral pieces', 'rigid decompositions'))
    print(f'{len(graphs)} physical graphs; {dict(total)}; {check_span()} affine-span tests.')

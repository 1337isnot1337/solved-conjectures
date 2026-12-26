"""Check fixed-forwarding compression and marked loads on physical vacancy rows."""

from collections import Counter, defaultdict
from graphlib import TopologicalSorter, CycleError
from itertools import combinations, permutations, product
from random import Random

from verify_two_vacancy_interpolation import compare, cycle_space, physical_rows


def identity_table(width):
    # Row O is the bitset of input masks that can reach O.
    return tuple(1 << mask for mask in range(1 << width))


def advance(table, gate):
    classes = defaultdict(int)
    keys = [(mask & ~gate, (mask & gate).bit_count()) for mask in range(len(table))]
    for key, inputs in zip(keys, table):
        classes[key] |= inputs
    return tuple(classes[key] for key in keys)


def compress(width, gates):
    table = identity_table(width)
    retained = []
    for gate in gates:
        extended = advance(table, gate)
        if extended != table:
            retained.append(gate)
            table = extended
    assert len(retained) <= width * (width - 1)
    return table, retained


def explicit_permutations(width, gates):
    wires = tuple(range(width))
    possible = {wires}
    for gate in gates:
        places = [p for p in wires if (1 << p) & gate]
        updated = set()
        for perm in possible:
            for values in permutations(perm[p] for p in places):
                new = list(perm)
                for p, value in zip(places, values):
                    new[p] = value
                updated.add(tuple(new))
        possible = updated
    rows = [0] * (1 << width)
    for perm in possible:
        for output in range(1 << width):
            origin = sum(1 << p for j, p in enumerate(perm) if output & (1 << j))
            rows[output] |= 1 << origin
    return tuple(rows)


def label_network(order, arcs, divergence, open_mark):
    """A baseline forwarding; each unit wire has a unique label along its path."""
    inputs = [v for v in order if divergence[v] == 5]
    outputs = [v for v in order if divergence[v] == -5]
    inlet = {v: list(range(5 * i, 5 * i + 5)) for i, v in enumerate(inputs)}
    width = 5 * len(inputs)
    tail, head = arcs[0][:2]
    marked_in = list(range(width, width + 4)) if open_mark else []
    width += len(marked_in)
    waiting = defaultdict(list)
    gates, outlet, marked_out = [], {}, []
    for v in order:
        labels = iter(sorted(waiting[v] + inlet.get(v, []) + (marked_in if v == head else [])))
        group = []
        for i, (a, b, cap, _) in enumerate(arcs):
            if a != v:
                continue
            segment = [next(labels) for _ in range(cap)]
            group.extend(segment)
            if i == 0:
                marked_out = segment
            if i or not open_mark:
                waiting[b].extend(segment)
        if v in outputs:
            outlet[v] = [next(labels) for _ in range(5)]
            group.extend(outlet[v])
        assert list(labels) == []
        gates.append(sum(1 << p for p in group))
    return width, inlet, outlet, gates, marked_in, marked_out


def boundary_masks(groups):
    result = []
    for size in range(len(groups) + 1):
        for selected in combinations(groups, size):
            mask = sum(1 << wire for v in selected for wire in groups[v])
            result.append((frozenset(selected), mask))
    return result


def marked_profiles(order, arcs, divergence, open_mark):
    width, inlet, outlet, gates, marked_in, marked_out = label_network(
        order, arcs, divergence, open_mark)
    if open_mark:
        transfer, _ = compress(width, gates)
    else:
        cut = order.index(arcs[0][0]) + 1
        before, _ = compress(width, gates[:cut])
        after, _ = compress(width, gates[cut:])
        mark = sum(1 << wire for wire in marked_out)
    profiles = set()
    for sources, initial in boundary_masks(inlet):
        for sinks, final in boundary_masks(outlet):
            if len(sources) != len(sinks):
                continue
            if open_mark:
                for q in range(5):
                    start = initial | sum(1 << w for w in marked_in[:q])
                    end = final | sum(1 << w for w in marked_out[:q])
                    if transfer[end] & (1 << start):
                        profiles.add((sources, sinks, q))
            else:
                for middle, starts in enumerate(before):
                    if starts & (1 << initial) and after[final] & (1 << middle):
                        profiles.add((sources, sinks, (middle & mark).bit_count()))
    return profiles


def check_native(n, edges):
    links, _, rows = physical_rows(n, edges, 0)
    counts = Counter()
    for i, (u, v) in enumerate(links):
        for A, B in product(rows[i, u], rows[i, v]):
            arcs = compare(links, A, B, i, u, v)
            graph = TopologicalSorter()
            divergence = [0] * n
            for a, b, cap, _ in arcs:
                graph.add(b, a)
                divergence[a] += cap
                divergence[b] -= cap
            try:
                order = list(graph.static_order())
            except CycleError:
                continue
            k = divergence.count(5)
            if k > 2:
                continue
            expected = set()
            for load in cycle_space(n, arcs):
                div = [0] * n
                for (a, b, _, _), units in zip(arcs, load):
                    div[a] += units
                    div[b] -= units
                expected.add((frozenset(a for a in order if div[a] == 5),
                              frozenset(b for b in order if div[b] == -5), load[0]))
            assert marked_profiles(order, arcs, divergence, False) == expected
            if k == 1:
                assert marked_profiles(order, arcs, divergence, True) == expected
            counts[k] += 1
            counts['interior'] += any(1 <= q <= 3 for _, _, q in expected)
    return counts


if __name__ == '__main__':
    rng = Random(362)
    removed = 0
    for width in range(2, 6):
        for _ in range(12):
            gates = [rng.randrange(1, 1 << width) for _ in range(12)]
            full = explicit_permutations(width, gates)
            table, retained = compress(width, gates)
            assert explicit_permutations(width, retained) == table == full
            removed += len(gates) - len(retained)
    assert removed > 0
    petersen = ([(i, (i + 1) % 5) for i in range(5)] +
                [(5 + i, 5 + (i + 2) % 5) for i in range(5)] +
                [(i, 5 + i) for i in range(5)])
    triangles = [(0, 1), (0, 3), (0, 4), (1, 4), (1, 8), (2, 4), (2, 7),
                 (2, 8), (3, 6), (3, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)]
    counts = check_native(10, petersen) + check_native(10, triangles)
    assert counts[1] and counts[2]
    # An acyclic unit-copy comparison in which both halves of the marked test matter.
    diamond = [(1, 2, 4, 0), (0, 1, 2, 1), (0, 2, 3, 2),
               (1, 3, 3, 3), (2, 3, 2, 4)]
    split = marked_profiles(list(range(4)), diamond, [5, 5, -5, -5], False)
    opened = marked_profiles(list(range(4)), diamond, [5, 5, -5, -5], True)
    assert split == opened
    assert (frozenset({0}), frozenset({2}), 2) in split
    print('48 exact permutation comparisons;', removed, 'junctions bypassed')
    print('Native acyclic comparisons:', counts[1], 'at k=1 and', counts[2], 'at k=2')
    print('Diamond mark loads:', sorted({q for _, _, q in split}))

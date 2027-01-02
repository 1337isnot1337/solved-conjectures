"""Check the nine-closure test and the unrestricted two-vertex recurrence."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from verify_euler_word_matching_parity import all_flows, perfect_matchings


def edge_key(edges):
    return tuple(sorted(tuple(sorted(edge)) for edge in edges))


@lru_cache(maxsize=None)
def ordinary_count(edges):
    """Ordinary ternary flow polynomial at three, by deletion and contraction."""
    if not edges:
        return 1
    (u, v), rest = edges[0], edges[1:]
    if u == v:
        return 2 * ordinary_count(rest)
    contracted = edge_key((u if a == v else a, u if b == v else b)
                          for a, b in rest)
    return ordinary_count(contracted) - ordinary_count(rest)


def open_edge(edges, distinguished):
    """Label the eight sockets. Keep both incidences when an old edge is a loop."""
    u, v = edges[distinguished]
    banks = [[], []]
    for i, edge in enumerate(edges):
        if i == distinguished:
            continue
        for side, vertex in enumerate(edge):
            if vertex == u or vertex == v:
                banks[int(vertex == v)].append((i, side))
    assert [len(bank) for bank in banks] == [4, 4]
    sockets = banks[0] + banks[1]
    positions = {incidence: j for j, incidence in enumerate(sockets)}
    wires = {}
    owners = {}
    untouched = []
    for i, (a, b) in enumerate(edges):
        if i == distinguished:
            continue
        first = positions.get((i, 0))
        last = positions.get((i, 1))
        if first is not None and last is not None:
            wires[first], wires[last] = last, first
        elif first is not None:
            owners[first] = b
        elif last is not None:
            owners[last] = a
        else:
            untouched.append((a, b))
    return sockets, wires, owners, untouched


def closure_count(pairing, wires, owners, untouched):
    mates = {a: b for x, y in pairing for a, b in ((x, y), (y, x))}
    reached = set()
    child = list(untouched)
    circles = 0
    for start in mates:
        if start in reached:
            continue
        stack = [start]
        ends = []
        while stack:
            socket = stack.pop()
            if socket in reached:
                continue
            reached.add(socket)
            stack.append(mates[socket])
            if socket in wires:
                stack.append(wires[socket])
            else:
                ends.append(owners[socket])
        if ends:
            assert len(ends) == 2
            child.append(tuple(ends))
        else:
            circles += 1
    return (2 ** circles * ordinary_count(edge_key(child))), circles


def matching_key(pairs):
    return tuple(sorted(tuple(sorted(pair)) for pair in pairs))


def short_bicycle(order, edges):
    """Take two chords in a breadth-first ball and the four paths to the root."""
    radius = (order-1).bit_length()
    radius = (radius+1)//2 + 2  # ceil(log_4(order)) + 2
    adjacency = [[] for _ in range(order)]
    for index, (u, v) in enumerate(edges):
        adjacency[u].append((v, index))
        adjacency[v].append((u, index))
    parent = {0: None}
    depth = {0: 0}
    queue = [0]
    for v in queue:
        if depth[v] == radius:
            continue
        for u, index in adjacency[v]:
            if u not in parent:
                parent[u] = (v, index)
                depth[u] = depth[v] + 1
                queue.append(u)
    tree = {entry[1] for entry in parent.values() if entry is not None}
    chords = [i for i, (u, v) in enumerate(edges)
              if i not in tree and u in parent and v in parent]
    assert len(chords) >= 2
    bicycle = set(chords[:2])
    for index in chords[:2]:
        for v in edges[index]:
            while parent[v] is not None:
                v, i = parent[v]
                bicycle.add(i)
    vertices = {v for i in bicycle for v in edges[i]}
    assert len(bicycle) == len(vertices) + 1
    assert len(bicycle) <= 4 * radius + 2
    return bicycle


def direct_minorities(edges, row):
    incidences = {}
    for i, (a, b) in enumerate(edges):
        incidences.setdefault(a, []).append(((i, 0), row[i]))
        incidences.setdefault(b, []).append(((i, 1), -row[i] % 3))
    result = {}
    for v, entries in incidences.items():
        signs = Counter(value for _, value in entries)
        assert sorted(signs.values()) == [1, 4]
        result[v] = next(slot for slot, value in entries if signs[value] == 1)
    return result


def check_graph(name, order, edges):
    rows = [direct_minorities(edges, row) for row in all_flows(order, edges)]
    simple = len(set(edge_key(edges))) == len(edges) and all(u != v for u, v in edges)
    assert len(rows) == ordinary_count(edge_key(edges))
    recurrence_sum = 0
    local_count = 0
    circle_count = 0
    majorities = {}
    for e, (u, v) in enumerate(edges):
        if u == v:
            continue
        sockets, wires, owners, untouched = open_edge(edges, e)
        distribution = Counter((sockets.index(row[u]), sockets.index(row[v]))
                               for row in rows if row[u] in sockets and row[v] in sockets)
        t1 = sum(distribution.values())
        t0 = sum(row[u] == (e, 0) and row[v] == (e, 1) for row in rows)
        majorities[e] = t1
        counts = {}
        totals = Counter()
        for pairing in perfect_matchings(list(range(8))):
            count, circles = closure_count(pairing, wires, owners, untouched)
            counts[matching_key(pairing)] = count
            cross = sum((a < 4) != (b < 4) for a, b in pairing)
            totals[cross] += count
            circle_count += int(circles > 0)
        assert len(counts) == 105
        assert totals[2] - 4 * totals[0] == 18 * t1
        assert 3 * totals[4] - totals[2] + totals[0] == 72 * t0
        recurrence_sum += 5 * totals[2] - 17 * totals[0] - 3 * totals[4]
        for left in perfect_matchings(list(range(4))):
            for right in perfect_matchings(list(range(4, 8))):
                baseline = counts[matching_key(left + right)]
                repaired = 0
                for i, j in product(range(2), repeat=2):
                    a, b = left[i]
                    c, d = right[j]
                    retained = left[1-i], right[1-j]
                    first = counts[matching_key(retained + ((a, c), (b, d)))]
                    second = counts[matching_key(retained + ((a, d), (b, c)))]
                    prescribed = sum(distribution[x, y]
                                     for x, y in product(*retained))
                    assert first + second - baseline == 2 * prescribed
                    if simple and prescribed:
                        assert 2 * prescribed >= 4 * 2**max(0, order//2-3)
                    repaired += prescribed
                    local_count += 1
                assert repaired == t1
    assert sum(majorities.values()) * 2 >= 3 * order * len(rows)
    assert recurrence_sum == 108 * order * len(rows)
    if simple:
        bicycle = short_bicycle(order, edges)
        assert (sum(majorities[i] for i in bicycle) > 0) == bool(rows)
    # Check BC2 on every connected bicycle obtained from one fixed spanning tree.
    tree = []
    classes = list(range(order))
    for i, (a, b) in enumerate(edges):
        if classes[a] != classes[b]:
            old, new = classes[b], classes[a]
            classes = [new if value == old else value for value in classes]
            tree.append(i)
    chords = set(majorities) - set(tree)
    bicycles = 0
    for e, f in combinations(chords, 2):
        tested = tree + [e, f]
        hits = sum(majorities[i] for i in tested)
        assert len(rows) <= hits <= len(tested) * len(rows)
        bicycles += 1
    print(f"{name}: {len(rows)} flows, {local_count} local identities, "
          f"{circle_count} closures with wire circles, {bicycles} bicycle tests")
    return local_count, circle_count, bicycles


def main():
    k6 = list(combinations(range(6), 2))
    cube = [(v, v ^ bit) for v in range(8) for bit in (1, 2, 4) if v < (v ^ bit)]
    # Two extra parallel copies of a coordinate matching augment the cube to degree five.
    augmented_cube = cube + [(v, v ^ 1) for v in range(0, 8, 2)] * 2
    bank = [(0, 1)] * 2 + [(0, 2)] * 2 + [(1, 2)] * 3
    bridged_banks = bank + [(a+3, b+3) for a, b in bank] + [(0, 3)]
    fixtures = [
        ("five-edge dipole", 2, [(0, 1)] * 5),
        ("loops at both ends", 2, [(0, 0), (1, 1)] + [(0, 1)] * 3),
        ("bridge and four loops", 2, [(0, 0)] * 2 + [(1, 1)] * 2 + [(0, 1)]),
        ("double-pair tetrahedron", 4,
         list(combinations(range(4), 2)) + [(0, 1), (2, 3)] * 2),
        ("bridged three-vertex banks", 6, bridged_banks),
        ("complete quintic", 6, k6),
        ("complete bipartite quintic", 10, list(product(range(5), range(5,10)))),
        ("augmented cube", 8, augmented_cube),
    ]
    totals = list(zip(*(check_graph(*fixture) for fixture in fixtures)))
    print("Totals:", *(sum(column) for column in totals))


if __name__ == "__main__":
    main()

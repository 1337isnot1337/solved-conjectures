"""Replay the signed-circuit certificate on one matching block and five joined blocks."""

from collections import Counter

from verify_layer_matching_ternary_obstruction import physical_graph
from verify_ternary_triple_restoration import divergence


def signed_circuits(n, edges, keys, reversed_roots=()):
    adjacency = [[] for _ in range(n)]
    for i in keys:
        a, b = edges[i]
        adjacency[a].append((i, b, 1))
        adjacency[b].append((i, a, -1))
    assert all(len(incident) in (0, 2) for incident in adjacency)
    values = [0] * len(edges)
    roots = []
    for i in keys:
        if values[i]:
            continue
        roots.append(i)
        start = edges[i][0]
        vertex = start
        while True:
            unseen = next((data for data in adjacency[vertex] if not values[data[0]]), None)
            if unseen is None:
                break
            edge, vertex, sign = unseen
            values[edge] = -sign if i in reversed_roots else sign
        assert vertex == start
    assert not any(divergence(n, edges, values))
    return values, roots


def check_labels(n, edges, labels):
    balances = [0] * n
    assert all(1 <= label <= 7 for label in labels)
    for (u, v), label in zip(edges, labels, strict=True):
        balances[u] ^= label
        balances[v] ^= label
    assert not any(balances)


def verify_currents(n, edges, old_hole_count, rows):
    for row in rows:
        assert all(abs(x) <= 1 for x in row)
        assert not any(divergence(n, edges, row))
    a, b, c = rows
    light = [x+y for x, y in zip(a, b, strict=True)]
    five = [x+2*y for x, y in zip(light, c, strict=True)]
    assert all(1 <= abs(x) <= 4 for x in five)
    assert not any(divergence(n, edges, five))
    assert all(light[-old_hole_count:])

    oriented = []
    current = []
    indicator = []
    for edge, s, heavy in zip(edges, light, c, strict=True):
        sign = -1 if s % 3 == 2 else 1
        oriented.append(edge if sign == 1 else edge[::-1])
        s *= sign
        heavy *= sign
        if s:
            assert s in (1, -2)
            y = 1 - heavy - int(s == -2)
            assert 0 <= y <= 2
            current.append(y)
        else:
            assert abs(heavy) == 1
            current.append(-heavy)
        indicator.append(int(s != 0))
    lhs = divergence(n, oriented, current)
    rhs = divergence(n, oriented, indicator)
    assert all(3*x == 2*y for x, y in zip(lhs, rhs, strict=True))
    return light, five


def check_one_block():
    rounds, ordinary, holes, _ = physical_graph(2)
    edges = [(u, v) for u, v, _, _ in ordinary] + holes
    labels = [int(e%3 in (0, 1)) + 2*int(e%3 in (0, 2)) + 4*(j%2)
              for _, _, e, j in ordinary] + [4] * len(holes)
    check_labels(64, edges, labels)
    original = [-2 if e%3 == 0 else 1 for _, _, e, _ in ordinary] + [0]*len(holes)
    assert not any(divergence(64, edges, original))
    circuit = [i for i, (_, _, e, _) in enumerate(ordinary) if e in (0, 2)]
    _, roots = signed_circuits(64, edges, circuit)
    assert len(roots) == 1 and all(labels[i] & 2 for i in circuit)
    for i in circuit:
        labels[i] ^= 1
    check_labels(64, edges, labels)
    rows = []
    for mask, roots, negative in (
        (2, [0, 33], ()),
        (4, [1, 3, 5, 7, 9, 16, 49], ()),
        (7, [0, 2, 4, 8, 10, 13, 19], (2, 8)),
    ):
        support = [i for i, label in enumerate(labels) if (label & mask).bit_count() % 2]
        values, actual_roots = signed_circuits(64, edges, support, negative)
        assert actual_roots == roots
        rows.append(values)
    light, five = verify_currents(64, edges, len(holes), rows)
    assert Counter(five) == {-4: 3, -3: 13, -2: 13, -1: 21, 1: 18, 2: 12, 3: 12, 4: 4}
    assert light.count(0) == 15 and len(holes) == 30
    reached = {0}
    while True:
        previous = len(reached)
        for (u, v), s in zip(edges, light, strict=True):
            if s and (u in reached or v in reached):
                reached.update((u, v))
        if len(reached) == previous:
            break
    assert len(reached) == 64
    return rounds + rounds[::-1], rows


def check_five_blocks(layers, base_rows):
    def site(layer, wire):
        return 4 + 6*layer + wire

    edges = []
    rows = [[] for _ in base_rows]
    for wire in range(6):
        source, color = divmod(wire, 3)
        path = ([source] + [site(i, wire) for i in range(50)]
                + [2 + (source+color) % 2])
        for j, edge in enumerate(zip(path, path[1:])):
            edges.append(edge)
            block = min(j//10, 4)
            local = j-10*block
            offset = 11*wire + (10-local if block%2 else local)
            for row, base in zip(rows, base_rows, strict=True):
                row.append(base[offset])
    for layer in range(50):
        block, local = divmod(layer, 10)
        backward = block % 2
        pairs = layers[local]
        assert pairs == layers[9-local]
        for k, (u, v) in enumerate(pairs):
            edges.append((site(layer, u), site(layer, v)))
            offset = 66 + 3*(9-local if backward else local) + k
            for row, base in zip(rows, base_rows, strict=True):
                row.append(-base[offset] if backward else base[offset])
    assert len(edges) == 456
    assert Counter(v for edge in edges for v in edge) == dict.fromkeys(range(304), 3)
    assert len({tuple(sorted(edge)) for edge in edges}) == len(edges)
    light, _ = verify_currents(304, edges, 150, rows)
    pairs = Counter(tuple(sorted(pair)) for layer in layers*5 for pair in layer)
    assert len(pairs) == 15 and set(pairs.values()) == {10}
    return light.count(0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    layers, rows = check_one_block()
    new_holes = check_five_blocks(layers, rows)
    print("One circuit translation produces a five-flow and a connected new ternary "
          "support covering all 30 old holes on 64 vertices.")
    print(f"The 304-vertex repeated block has an integer five-flow and a restorable "
          f"new ternary row with {new_holes} zeros covering all 150 old holes.")

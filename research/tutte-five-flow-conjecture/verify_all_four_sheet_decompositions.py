"""Fixed-data obstruction. No external packages are needed."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from typing import NamedTuple


class Edge(NamedTuple):
    u: int
    v: int
    kind: str
    g: int
    center: int = 0


INNER = (0, 1, 5, 3, 2, 6, 4)
SEVEN_G = (0, 0, 0, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0)


def ring(vertices, values, centers):
    return [Edge(u, v, 'F', g, c) for u, v, g, c in
            zip(vertices, vertices[1:] + vertices[:1], values, centers)]


def build():
    edges = ring(list(range(7)), SEVEN_G[:7], [2, 3, 2, 3, 2, 3, 2])
    edges += ring([7 + v for v in INNER], SEVEN_G[7:14], [2, 3, 2, 3, 2, 3, 2])
    for i, g in enumerate(SEVEN_G[14:]):
        # Normalize every marked edge to the orientation of g.
        edges.append(Edge(i, i + 7, 'L', g) if i else Edge(7, 0, 'U', 1))

    def site(side, row, position):
        return 14 + 20 * side + 5 * row + position

    to_splice = []
    for side in range(2):
        sense = 1 - 2 * side
        for row in range(4):
            if not side and row < 2:
                to_splice.append(len(edges) + 2)
            edges += ring([site(side, row, p) for p in range(5)],
                          [sense * v for v in (0, 0, -1, 0, 1)],
                          [5 - c if side else c for c in (3, 2, 3, 3, 2)])
        for i, target in enumerate((1, 2, 3, 0)):
            edges.append(Edge(site(side, i // 2, 2 * (i % 2)), site(side, target, 4), 'L', sense))
        for row in (0, 2):
            edges.append(Edge(site(side, row, 1), site(side, row + 1, 1), 'L', 0))
    for row in range(4):
        edges.append(Edge(site(1, row, 3), site(0, row, 3), 'U', 1))
    for i, (row, position) in enumerate(((2, 0), (3, 0), (2, 2), (3, 2))):
        edges.append(Edge(site(0, 2 + i // 2, 2 * (i % 2)), site(1, row, position), 'L', 1))
    for i, j in zip((3, 8), to_splice):
        a, b = edges[i], edges[j]
        assert a[2:] == b[2:] == ('F', -1, 3)
        edges[i], edges[j] = a._replace(v=b.v), b._replace(v=a.v)
    return edges


def divergence(edges, values):
    order = 1 + max(max(e.u, e.v) for e in edges)
    result = [0] * order
    assert len(edges) == len(values)
    for e, value in zip(edges, values):
        result[e.u] += value
        result[e.v] -= value
    return result


def components(edges, vertices):
    adj = [[] for _ in range(vertices)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    labels = [-1] * vertices
    for s in range(vertices):
        if labels[s] >= 0:
            continue
        queue = [s]
        labels[s] = s
        for u in queue:
            for v in adj[u]:
                if labels[v] < 0:
                    labels[v] = s
                    queue.append(v)
    return labels


def check_host(edges):
    pairs = [(e.u, e.v) for e in edges]
    assert len(pairs) == len({tuple(sorted(pair)) for pair in pairs}) == 81
    assert Counter(x for pair in pairs for x in pair) == Counter({i: 3 for i in range(54)})
    assert not any(divergence(edges, [e.g for e in edges]))
    labels = components([e[:2] for e in edges if e.kind == 'F'], 54)
    assert sorted(Counter(labels).values()) == [5] * 6 + [12, 12]
    which = {v: i for i, v in enumerate(sorted(set(labels)))}
    matching = [(which[labels[e.u]], which[labels[e.v]], e.kind) for e in edges if e.kind != 'F']
    marks = {i for i, (*_, kind) in enumerate(matching) if kind == 'U'}
    assert len(marks) == 5
    for extra in combinations(set(range(len(matching))) - marks, 2):
        chosen = marks | set(extra)
        first = [edge[:2] for i, edge in enumerate(matching) if i in chosen]
        complement = [edge[:2] for i, edge in enumerate(matching) if i not in chosen]
        if len(set(components(first, 8))) == len(set(components(complement, 8))) == 1:
            break
    else:
        raise AssertionError('no containing tree with connected complement')
    mark_degrees = Counter(v for i in marks for v in matching[i][:2])
    assert all(mark_degrees[which[v]] % 2 == size % 2 for v, size in Counter(labels).items())

    check_width_three(pairs, 54)


def check_width_three(pairs, order):
    # A set of edges lies in cut space exactly when the XOR of its fundamental
    # cycle incidence vectors vanishes. Check all subsets of size one to three.
    adj = [[] for _ in range(order)]
    for i, (u, v) in enumerate(pairs):
        adj[u].append((v, i))
        adj[v].append((u, i))
    queue, parent = [0], {0: (0, -1)}
    for u in queue:
        for v, i in adj[u]:
            if v not in parent:
                parent[v] = u, i
                queue.append(v)
    assert len(queue) == order
    tree = {i for _, i in parent.values()}
    parity, code = [0] * order, [0] * len(pairs)
    for i, (u, v) in enumerate(pairs):
        if i not in tree:
            code[i] = 1 << i
            parity[u] ^= code[i]
            parity[v] ^= code[i]
    for v in reversed(queue[1:]):
        u, i = parent[v]
        code[i] = parity[v]
        parity[u] ^= parity[v]
    assert 0 not in code and len(set(code)) == len(pairs)
    cuts = {tuple(sorted((a, b, c))) for a, b, c in combinations(range(len(pairs)), 3)
            if code[a] ^ code[b] ^ code[c] == 0}
    assert cuts == {tuple(sorted(i for _, i in incident)) for incident in adj}


def check_seven():
    size = 7
    c = (2, 3, 2, 3, 2, 3, 2)
    options = []
    for spokes in product((0, -2), *((-1, 1),) * 6):
        if sum(spokes):
            continue
        ring_options = []
        for j, sites in enumerate((range(size), INNER)):
            allowed = []
            for initial in range(1, 5):
                values, x = [], initial
                for site in sites:
                    x += (2 * j - 1) * spokes[site]
                    values.append(x)
                if all(abs(value - center) == 1 and
                       (g != 5 - 2 * center or value == (3 if center == 2 else 2))
                       for value, center, g in zip(values, c, SEVEN_G[j*size:])):
                    allowed.append(tuple(values))
            ring_options.append(allowed)
        for outer, inner in product(*ring_options):
            options.append(outer + inner + spokes)
    assert len(options) == 9
    # Store the incoming ring currents at label zero and the physical spoke signs.
    signatures = [(row[6], row[13], row[14],
                   ''.join('+' if x == 1 else '-' for x in row[15:]))
                  for row in options]
    assert signatures == [
        (1, 3, 0, '--+-++'), (1, 3, 0, '--++-+'),
        (1, 3, 0, '-+--++'), (3, 3, 0, '-+++--'),
        (3, 1, 0, '+-+-+-'), (3, 1, 0, '++--+-'),
        (1, 3, -2, '+-+-++'), (1, 3, -2, '+-++-+'),
        (1, 3, -2, '++--++')]
    total = tuple(2*g + (10 if i < 2*size else 0) for i, g in enumerate(SEVEN_G))
    multisets = [rows for rows in combinations_with_replacement(range(len(options)), 4)
                 if tuple(map(sum, zip(*(options[i] for i in rows)))) == total]
    assert multisets == [(0, 3, 5, 7), (1, 3, 4, 8), (1, 3, 5, 6), (2, 3, 4, 7)]
    candidates = [a for a in product(range(1, 5), repeat=4) if a[0] == 1 and
                  all((sum(a) - 2*x) % 5 for x in a)]
    assert len(candidates) == 32
    failed = Counter()
    by_multiset = []
    for rows in multisets:
        types = Counter()
        for a in candidates:
            values = [sum(x*y for x, y in zip(column, a)) % 5
                      for column in zip(*(options[i] for i in rows))]
            if 0 in values[14:]:
                failed['matching'] += 1
                types['matching'] += 1
            else:
                if len(set(values[:7])) == 5:
                    types['outer'] += 1
                else:
                    assert len(set(values[7:14])) == 5
                    types['inner'] += 1
                failed['ring'] += 1
        by_multiset.append((types['matching'], types['outer'], types['inner']))
    assert by_multiset == [(28, 1, 3), (28, 2, 2), (22, 5, 5), (28, 0, 4)]
    assert failed == {'matching': 106, 'ring': 22}
    return failed


def edge_coloring(edges):
    # A proper cubic three-edge-coloring gives a nowhere-zero Klein four-flow.
    used, colors = [0] * 54, [0] * len(edges)

    def color():
        best, mask = None, 0
        for i, e in enumerate(edges):
            if colors[i]:
                continue
            available = 7 & ~(used[e.u] | used[e.v])
            if not available:
                return False
            if best is None or available.bit_count() < mask.bit_count():
                best, mask = i, available
        if best is None:
            return True
        e = edges[best]
        while mask:
            bit = mask & -mask
            mask ^= bit
            colors[best] = bit
            used[e.u] |= bit
            used[e.v] |= bit
            if color():
                return True
            used[e.u] ^= bit
            used[e.v] ^= bit
            colors[best] = 0
        return False

    assert color() and used == [7] * 54
    return ''.join(str(x.bit_length()) for x in colors)


BASE_SHEETS = (0x1a3c31af2cf2843562084, 0x1d0a158c6d7a9ce498a51,
               0x168134ed7bb3d4a0728c7, 0x0e50bda563d096a7afe15)
SWITCHED_SHEETS = (0x1a50b1a567d286a6728c7, 0x0e3c3daf28f09434728c7,
                   0x168134ed7bb3d4a193a90, 0x1d0a158c6d7a9ce5afe15)


def verify_tuple(edges, masks):
    rows = []
    for mask in masks:
        assert mask.bit_length() <= len(edges)
        current = [(e.center - 1 if e.kind == 'F' else 0 if e.kind == 'U' else -1)
                   + 2 * ((mask >> i) & 1) for i, e in enumerate(edges)]
        assert not any(divergence(edges, current))
        rows.append(current)
    assert all(sum(col) == 2*e.g + (10 if e.kind == 'F' else 0)
               for col, e in zip(zip(*rows), edges))
    assert all(sum(bool(row[i]) for row in rows) == 1
               for i, e in enumerate(edges) if e.kind == 'U')
    return rows


def check_exchange(edges):
    cycle = (1, 2, 9, 13, 11, 7, 8)
    pairs = set(zip(cycle, cycle[1:] + cycle[:1]))
    changed, update = [], []
    for e in edges:
        delta = int(e[:2] in pairs) - int((e.v, e.u) in pairs)
        assert not delta or e.kind != 'U'
        changed.append(e._replace(g=e.g + delta))
        update.append(delta)
    assert sum(map(abs, update)) == 7 and not any(divergence(edges, update))
    assert all(abs(e.g) <= 1 for e in changed)
    rows = verify_tuple(changed, SWITCHED_SHEETS)
    labels = components([e[:2] for e in edges if e.kind == 'F'], 54)
    shifts = dict(zip(sorted(set(labels)), (2, 1, 4, 4, 3, 1, 3, 1)))
    result = [(x + 2*e.g + (shifts[labels[e.u]] if e.kind == 'F' else 0)) % 5
              for x, e in zip(rows[2], changed)]
    assert all(result) and all(z % 5 == 0 for z in divergence(edges, result))
    return result


def check_socket_distances(edges):
    adjacency = [[] for _ in range(54)]
    sockets = []
    for e in edges:
        if e.kind == 'F' and e.u in (26, 31):
            sockets.extend((e.u, e.v))
        else:
            adjacency[e.u].append(e.v)
            adjacency[e.v].append(e.u)
    assert sockets == [26, 27, 31, 32]
    distances = []
    for i, source in enumerate(sockets):
        distance = {source: 0}
        queue = [source]
        for u in queue:
            for v in adjacency[u]:
                if v not in distance:
                    distance[v] = distance[u] + 1
                    queue.append(v)
        distances.extend(distance[v] for v in sockets[i+1:])
    assert distances == [4, 3, 4, 5, 5, 3]


def check_amplification(edges, successful, n):
    host = []
    for i in range(n):
        for e in edges:
            is_join = e.kind == 'F' and e.u in (26, 31)
            if is_join:
                assert (e.g, e.center) == (-1, 3)
            destination = (i + 1) % n if is_join else i
            host.append(e._replace(u=54*i + e.u, v=54*destination + e.v))
    check_width_three([e[:2] for e in host], 54*n)
    assert all(z % 5 == 0 for z in divergence(host, successful * n))
    assert not any(divergence(host, [e.g for e in host]))
    repeated_masks = [sum(mask << (81*i) for i in range(n)) for mask in BASE_SHEETS]
    verify_tuple(host, repeated_masks)


if __name__ == '__main__':
    host = build()
    check_host(host)
    verify_tuple(host, BASE_SHEETS)
    successful = check_exchange(host)
    check_socket_distances(host)
    for copies in (2, 3):
        check_amplification(host, successful, copies)
    print('54 vertices, 81 edges, 8 factor circuits, 5 marks, 54 trivial 3-cuts')
    print('two heptagons: 9 individual sections, 4 multisets, 32 coefficient directions')
    print('128 impossible combinations:', dict(check_seven()))
    print('one directed seven-cycle exchange gives a full matching-safe sheet')
    print('108- and 162-vertex splices reproduce the cyclic cut and successful flow checks')
    print('proper three-edge-coloring:', edge_coloring(host))

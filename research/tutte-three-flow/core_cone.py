#!/usr/bin/env python3
"""Exact certificates for five-connected boundary concentration."""

from collections import Counter, defaultdict
from itertools import product

from cone_boundary import gadget, gray_census, shore
from tensor_sections import count


def boundary_census(n, edges, ports):
    """Enumerate internal orientations, allowing repeated port endpoints."""
    powers = [3 ** v for v in range(n)]
    prescribed = defaultdict(list)
    for signs in product((-1, 1), repeat=len(ports)):
        residues = [0] * n
        for v, sign in zip(ports, signs):
            residues[v] = (residues[v] + sign) % 3
        prescribed[sum(x * p for x, p in zip(residues, powers))].append(signs)
    residue = [0] * n
    for u, v in edges:
        residue[u] = (residue[u] + 1) % 3
        residue[v] = (residue[v] - 1) % 3
    code = sum(x * p for x, p in zip(residue, powers))
    signs = [1] * len(edges)
    result = Counter()
    for step in range(1 << len(edges)):
        if step:
            e = (step & -step).bit_length() - 1
            u, v = edges[e]
            for vertex, change in ((u, -2 * signs[e]), (v, 2 * signs[e])):
                old = residue[vertex]
                residue[vertex] = (old + change) % 3
                code += (residue[vertex] - old) * powers[vertex]
            signs[e] *= -1
        for boundary in prescribed.get(code, ()):
            result[boundary] += 1
    return dict(result)


def cut_minimum(n, edges):
    """Exact Gray-code enumeration of cuts avoiding vertex n-1."""
    adjacency = [[] for _ in range(n)]
    for u, v in edges:
        adjacency[u].append(v)
        adjacency[v].append(u)
    mask, size, minimum, orders = 0, 0, len(edges) + 1, Counter()
    for step in range(1, 1 << (n - 1)):
        v = (step & -step).bit_length() - 1
        change = len(adjacency[v]) - 2 * sum(mask >> u & 1 for u in adjacency[v])
        size += -change if mask >> v & 1 else change
        mask ^= 1 << v
        if size < minimum:
            minimum, orders = size, Counter()
        if size == minimum:
            orders[mask.bit_count()] += 1
    return minimum, dict(orders)


def six_port():
    edges, ports = gadget()
    edges.remove((0, 3))
    return edges, ports + [0, 3]


def chain(k):
    """Open five-port graph; closing its ports produces a simple graph."""
    edges, head_ports = shore()
    block, ports = six_port()
    previous = head_ports[:3]
    for j in range(k):
        offset = 9 + 18 * j
        edges += [(u + offset, v + offset) for u, v in block]
        left = [ports[i] + offset for i in (0, 1, 5)]
        edges += list(zip(previous, left))
        previous = [ports[i] + offset for i in (2, 3, 4)]
    return 9 + 18 * k, edges, head_ports[3:] + previous


def main():
    head_edges, head_ports = shore()
    assert cut_minimum(9, head_edges)[0] == 4
    assert cut_minimum(10, head_edges + [(9, v) for v in head_ports])[0] == 5
    head = gray_census(9, head_edges, head_ports)

    modified = head_edges.copy()
    modified.remove((0, 3))
    half = boundary_census(9, modified, head_ports + [0, 3])
    _, half_tensor = count(9, modified, ports=head_ports + [0, 3])
    assert half == half_tensor

    # Assemble the six-port tensor from two independently enumerated halves.
    assembled = {}
    for boundary in product((-1, 1), repeat=6):
        total = 0
        for internal in product((-1, 1), repeat=3):
            x, y, z = internal
            a = (x, y, boundary[0], z, boundary[1], boundary[4], boundary[5])
            b = (-x, -y, boundary[2], -z, boundary[3])
            total += half.get(a, 0) * head.get(b, 0)
        if total:
            assembled[boundary] = total
    edges, ports = six_port()
    _, tensor = count(18, edges, ports=ports)
    assert assembled == tensor
    assert cut_minimum(18, edges)[0] == 3
    assert cut_minimum(19, edges + [(18, v) for v in ports])[0] == 5
    print('Verified all primitive cuts and independent 2^19/2^20 orientation censuses.')

    def entry(left, right):
        boundary = [0] * 6
        for i, x in zip((0, 1, 5), left):
            boundary[i] = x
        for i, x in zip((2, 3, 4), right):
            boundary[i] = -x
        return tensor.get(tuple(boundary), 0)

    blocks = []
    for charge in (0, 1, 2):
        states = [s for s in product((-1, 1), repeat=3) if sum(s) % 3 == charge]
        blocks.append([[entry(l, r) for r in states] for l in states])
    zero = [[1122, 1068], [1068, 1122]]
    charged = [[205, 211, 575], [299, 309, 805], [205, 211, 575]]
    assert blocks[0] == [[16 * x for x in row] for row in zero]
    assert blocks[1] == [[16 * x for x in row] for row in charged]
    assert blocks[2] == [row[::-1] for row in blocks[1][::-1]]
    assert max(sum(charged[i][j] for i in range(3)) for j in range(3)) == 1955 < 2190
    print('Verified charge0 eigenvalues 16*(2190,54), charged column bound 16*1955.')

    active = [108, 88, 68]
    for k in (1, 2):
        active = [sum(active[i] * charged[i][j] for i in range(3)) for j in range(3)]
        n, graph, boundary = chain(k)
        closed = graph + [(n, v) for v in boundary]
        assert len(closed) == len({frozenset(e) for e in closed})
        assert all(sum(v in e for e in closed) == 5 for v in range(n + 1))
        _, t = count(n, graph, ports=boundary)
        actual = [t[tuple(-1 if i == j else 1 for i in range(5))] for j in range(5)]
        expected = [74 * 2190 ** k + 14 * 54 ** k,
                    74 * 2190 ** k - 14 * 54 ** k] + active
        assert actual == [16 ** k * x for x in expected]
        assert len(t) == 10 and all(x > 0 for x in t.values())
        print(f'k={k}: verified simple 5-regular closure and full boundary formula:', actual)


if __name__ == '__main__':
    main()

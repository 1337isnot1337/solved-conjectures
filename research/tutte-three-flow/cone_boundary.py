#!/usr/bin/env python3
"""Exact finite certificate for the boundary-cone obstruction.

The limiting and connectivity arguments are in CONE-OBSTRUCTION.md.
No third-party packages or floating-point arithmetic are used.
"""

from collections import Counter

from tensor_sections import count, scalar


def shore():
    edges = [(0, 5), (0, 1), (0, 4), (0, 3),
             (1, 5), (1, 8), (1, 4),
             (2, 8), (2, 4), (2, 7), (2, 3), (2, 6),
             (3, 6), (3, 8), (4, 5), (5, 7), (5, 6),
             (6, 8), (6, 7), (7, 8)]
    return edges, [0, 1, 3, 4, 7]


def gray_census(n, edges, ports):
    """Independently enumerate every internal orientation in Gray-code order."""
    incidence = [[] for _ in range(n)]
    divergence = [0] * n
    for e, (u, v) in enumerate(edges):
        incidence[u].append(e)
        incidence[v].append(e)
        divergence[u] += 1
        divergence[v] -= 1
    port_set = set(ports)

    def invalid(v):
        # One port must cancel a nonzero residue; a vertex without ports
        # must already have residue zero.
        return (divergence[v] % 3 == 0) if v in port_set else (divergence[v] % 3 != 0)

    bad = sum(invalid(v) for v in range(n))
    result = Counter()
    signs = [1] * len(edges)
    for step in range(1 << len(edges)):
        if step:
            edge = (step & -step).bit_length() - 1
            u, v = edges[edge]
            bad -= invalid(u) + invalid(v)
            divergence[u] -= 2 * signs[edge]
            divergence[v] += 2 * signs[edge]
            signs[edge] *= -1
            bad += invalid(u) + invalid(v)
        if bad == 0:
            boundary = tuple(1 if divergence[v] % 3 == 1 else -1 for v in ports)
            result[boundary] += 1
    return dict(result)


def gadget():
    edges, ports = shore()
    edges = edges + [(u + 9, v + 9) for u, v in edges]
    edges += [(ports[i], ports[i] + 9) for i in (0, 1, 3)]
    return edges, [ports[2], ports[4], ports[2] + 9, ports[4] + 9]


def main():
    edges, ports = shore()
    closed = edges + [(9, v) for v in ports]
    assert len(closed) == len({frozenset(e) for e in closed}) == 25
    assert all(sum(v in e for e in closed) == 5 for v in range(10))
    # Taking the shore opposite vertex9 represents every nontrivial cut
    # exactly once. This includes the cut separating all nine vertices.
    minimum = min(sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in closed)
                  for mask in range(1, 1 << 9))
    assert minimum == 5

    _, tensor = count(9, edges, ports=ports)
    census = gray_census(9, edges, ports)
    assert tensor == census
    minority = [tensor[tuple(-1 if i == j else 1 for i in range(5))]
                for j in range(5)]
    assert minority == [108, 88, 68, 88, 60]
    assert len(tensor) == 10
    print('Verified 5-edge connectivity and all 2^20 internal orientations.')
    print('Five-port minority counts:', minority)

    edges, ports = gadget()
    _, tensor = count(18, edges, ports=ports)
    patterns = [(1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]
    signature = tuple(tensor[p] for p in patterns)
    assert signature == (16 * 1697, 16 * 510, 16 * 514)
    assert len(tensor) == 6
    for p in patterns:
        assert tensor[p] == tensor[tuple(-x for x in p)]
    assert signature[0] > signature[1] + signature[2]
    print('Four-port signature:', signature)

    # The quotient with two vertices and four parallel edges is Eulerian.
    # Verify its expanded graph by a full, independent scalar contraction.
    expanded = edges + [(u + 18, v + 18) for u, v in edges]
    expanded += [(v, v + 18) for v in ports]
    glued = scalar(36, expanded)
    assert glued == 2 * sum(x * x for x in signature)
    print('Two-gadget closed contraction:', glued)

    # Independent matrix multiplication verifies the stated transfer powers
    # for these finite controls; the formula for every k is proved in the note.
    matrix = [[1697, 0, 0, 0], [0, 514, 510, 0],
              [0, 510, 514, 0], [0, 0, 0, 1697]]
    power = [[int(i == j) for j in range(4)] for i in range(4)]
    for k in range(1, 21):
        power = [[sum(power[i][r] * matrix[r][j] for r in range(4))
                  for j in range(4)] for i in range(4)]
        assert power[0][0] == power[3][3] == 1697 ** k
        assert power[1][2] == power[2][1] == (1024 ** k - 4 ** k) // 2
        assert power[1][1] == power[2][2] == (1024 ** k + 4 ** k) // 2
    print('Verified transfer formula for k=1,...,20 using exact matrix products.')


if __name__ == '__main__':
    main()

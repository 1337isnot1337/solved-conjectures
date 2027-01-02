#!/usr/bin/env python3
"""Exact checks of the multiplicative-Fourier loop expansion for cubic graphs.

No floating-point arithmetic or external packages are used. The 4-flow side
enumerates all binary-pair circulations, including zero edges; the 5-flow
side independently enumerates nonzero spanning-forest coordinates.
"""

from collections import Counter
from itertools import product

from tensor_sections import enumerate_flows, petersen


def all_four_flows(n, edges):
    """All flows with group F2 x F2, using XOR in spanning-forest coordinates."""
    parent = list(range(n))

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    adjacency = [[] for _ in range(n)]
    chords = []
    for e, (u, v) in enumerate(edges):
        assert u != v
        a, b = root(u), root(v)
        if a == b:
            chords.append(e)
        else:
            parent[a] = b
            adjacency[u].append((v, e))
            adjacency[v].append((u, e))
    previous, order = {}, []
    for r in range(n):
        if r in previous:
            continue
        previous[r] = (None, None)
        stack = [r]
        while stack:
            u = stack.pop()
            order.append(u)
            for v, e in adjacency[u]:
                if v not in previous:
                    previous[v] = (u, e)
                    stack.append(v)
    for values in product(range(4), repeat=len(chords)):
        divergence = [0] * n
        flow = [0] * len(edges)
        for e, x in zip(chords, values):
            flow[e] = x
            u, v = edges[e]
            divergence[u] ^= x
            divergence[v] ^= x
        for v in reversed(order):
            u, e = previous[v]
            if u is None:
                assert divergence[v] == 0
            else:
                flow[e] = divergence[v]
                divergence[u] ^= divergence[v]
        yield flow


def loop_coefficients(n, edges):
    """Coefficient of t^j is sum (-1)^n2 3^n0 over flows with n3=2j."""
    incidence = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        incidence[u].append(e)
        incidence[v].append(e)
    assert all(len(es) == 3 for es in incidence)
    coefficients = Counter()
    strata = Counter()
    for flow in all_four_flows(n, edges):
        degrees = Counter(sum(flow[e] != 0 for e in es) for es in incidence)
        assert not degrees[1] and degrees[3] % 2 == 0
        weight = (-1) ** degrees[2] * 3 ** degrees[0]
        coefficients[degrees[3] // 2] += weight
        strata[degrees[0], degrees[2], degrees[3]] += 1
    return coefficients, strata


def local_fourier_check():
    """Check every Gaussian-integer numerator 12*mu(k), exactly."""
    # Complex characters represented as pairs of integers, never floats.
    roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
    logs = {1: 0, 2: 1, 4: 2, 3: 3}
    triples = [s for s in product(range(1, 5), repeat=3) if sum(s) % 5 == 0]
    assert len(triples) == 12
    for ks in product(range(4), repeat=3):
        terms = [roots[sum(k * logs[s] for k, s in zip(ks, values)) % 4]
                 for values in triples]
        actual = tuple(sum(x[j] for x in terms) for j in range(2))
        nonzero = sorted(k for k in ks if k)
        if not nonzero:
            expected = (12, 0)
        elif sorted(ks) == [0, 1, 3]:
            expected = (4, 0)
        elif sorted(ks) == [0, 2, 2]:
            expected = (-4, 0)
        elif nonzero == [1, 1, 2]:
            expected = (-4, -8)
        elif nonzero == [2, 3, 3]:
            expected = (-4, 8)
        else:
            expected = (0, 0)
        assert actual == expected, (ks, actual, expected)


def leading_residue(coefficients):
    """Return the minimum term valuation, its locations, and leading residue."""
    terms = {j: a * 5 ** j for j, a in coefficients.items() if a}
    valuations = {}
    for j, value in terms.items():
        k = 0
        while value % 5 == 0:
            value //= 5
            k += 1
        valuations[j] = k
    r = min(valuations.values())
    leaders = sorted(j for j, k in valuations.items() if k == r)
    return r, leaders, sum(terms[j] // 5 ** r for j in leaders) % 5


def assert_bridgeless(n, edges):
    for removed in range(len(edges)):
        adjacency = [[] for _ in range(n)]
        for e, (u, v) in enumerate(edges):
            if e != removed:
                adjacency[u].append(v)
                adjacency[v].append(u)
        seen, stack = {0}, [0]
        while stack:
            for v in adjacency[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        assert len(seen) == n


def verify_graph(name, n, edges, expected):
    coefficients, _ = loop_coefficients(n, edges)
    rhs = sum(a * 5 ** j for j, a in coefficients.items())
    count = sum(1 for _ in enumerate_flows(n, edges))
    assert count == expected and rhs == (1 << n) * count
    print(name, 'coefficients:', dict(sorted(coefficients.items())))
    print('  exact contraction:', rhs, '=', (1 << n), '*', count)
    print('  leading arithmetic certificate:', leading_residue(coefficients))
    return coefficients


def main():
    local_fourier_check()
    verify_graph('three parallel edges', 2, [(0, 1)] * 3, 12)
    verify_graph('K4', 4, [(u, v) for u in range(4) for v in range(u + 1, 4)], 24)
    verify_graph('K3,3', 6, [(u, v) for u in range(3) for v in range(3, 6)], 60)
    verify_graph('Petersen', 10, petersen(), 240)
    bridged = ([(0, 1)] * 2 + [(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)]
               + [(4, 5)] * 2)
    verify_graph('bridged cubic control', 6, bridged, 0)
    # A bridgeless control with three tied minimum-valuation terms.
    tied = [(0, 1), (0, 9), (0, 6), (1, 11), (1, 3), (2, 7),
            (2, 3), (2, 11), (3, 4), (4, 5), (4, 11), (5, 6),
            (5, 9), (6, 10), (7, 10), (7, 8), (8, 10), (8, 9)]
    assert_bridgeless(12, tied)
    coeff = verify_graph('tied-valuation control', 12, tied, 600)
    assert coeff == {0: 538200, 1: 960, 2: -696, 3: 1056,
                     4: 840, 5: 288, 6: 24}
    assert leading_residue(coeff) == (2, [0, 1, 2], 4)
    # Even the combined leading residue can vanish in a bridgeless graph.
    # The actual contraction remains nonzero, with valuation three.
    cancelled = [(0, 2), (0, 8), (0, 15), (1, 6), (1, 4), (1, 13),
                 (2, 11), (2, 7), (3, 7), (3, 15), (3, 8), (4, 9),
                 (4, 17), (5, 9), (5, 15), (5, 8), (6, 12), (6, 10),
                 (7, 10), (9, 14), (10, 17), (11, 16), (11, 13),
                 (12, 16), (12, 14), (13, 14), (16, 17)]
    assert_bridgeless(18, cancelled)
    coeff = verify_graph('cancelled-leading-residue control', 18, cancelled, 6000)
    assert coeff == {0: 401973600, 1: -9513840, 2: -1552716, 3: -95640,
                     4: -61428, 5: 30000, 6: 20748, 7: 5928, 8: 852, 9: 48}
    assert leading_residue(coeff) == (2, [0, 1, 2], 0)


if __name__ == '__main__':
    main()

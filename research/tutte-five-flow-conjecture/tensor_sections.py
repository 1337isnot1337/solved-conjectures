#!/usr/bin/env python3
"""Exact magnitude sections of the cubic Z/5Z flow tensor.

A section is counted by a signed-graph consistency check. Independently,
spanning-tree elimination enumerates all nonzero flows for small examples.
This is a finite verifier and reformulation, not a proof of the 5-flow conjecture.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def magnitude(x):
    if x % 5 == 0:
        raise ValueError("A nonzero residue is required.")
    return min(x % 5, (-x) % 5)


def section(n, edges, colors):
    """Return (exact count, one flow) in an edge-magnitude section.

    All vertices must have degree three. A color is magnitude 1 or 2.
    The returned flow follows the listed edge directions, with values in 1..4.
    """
    if len(colors) != len(edges) or any(x not in (1, 2) for x in colors):
        raise ValueError("Give one magnitude in {1,2} for every edge.")
    incident = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        if u == v:
            raise ValueError("This cubic-section checker excludes loops.")
        incident[u].append(e)
        incident[v].append(e)
    if any(len(es) != 3 for es in incident):
        raise ValueError("The graph must be cubic.")
    # At a vertex the outward values are (a,a,-2a). If the repeated
    # magnitude is 1, the minority magnitude 2 has the opposite sign.
    # If the repeated magnitude is 2, the minority value has magnitude
    # 1 and the same sign, since -4 == 1 modulo 5.
    r = {}
    for v, es in enumerate(incident):
        values = [colors[e] for e in es]
        if len(set(values)) == 1:
            return 0, None
        majority = 1 if values.count(1) == 2 else 2
        for e in es:
            r[v, e] = -1 if majority == 1 and colors[e] == 2 else 1

    adjacency = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        tau = -r[u, e] * r[v, e]
        adjacency[u].append((v, tau))
        adjacency[v].append((u, tau))
    signs = {}
    components = 0
    for root in range(n):
        if root in signs:
            continue
        components += 1
        signs[root] = 1
        stack = [root]
        while stack:
            u = stack.pop()
            for v, tau in adjacency[u]:
                required = signs[u] * tau
                if v in signs:
                    if signs[v] != required:
                        return 0, None
                else:
                    signs[v] = required
                    stack.append(v)
    flow = tuple((signs[u] * r[u, e] * colors[e]) % 5
                 for e, (u, v) in enumerate(edges))
    divergence = [0] * n
    for (u, v), x in zip(edges, flow):
        assert x != 0
        divergence[u] += x
        divergence[v] -= x
    assert all(x % 5 == 0 for x in divergence)
    return 1 << components, flow


def enumerate_flows(n, edges):
    """Independent exact contraction using spanning-forest coordinates."""
    parent = list(range(n))
    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    tree, chords = [], []
    adjacency = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        a, b = root(u), root(v)
        if a == b:
            chords.append(e)
        else:
            parent[a] = b
            tree.append(e)
            adjacency[u].append((v, e))
            adjacency[v].append((u, e))
    order, previous = [], {}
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
    for values in product(range(1, 5), repeat=len(chords)):
        divergence = [0] * n
        flow = [0] * len(edges)
        for e, x in zip(chords, values):
            u, v = edges[e]
            flow[e] = x
            divergence[u] += x
            divergence[v] -= x
        feasible = True
        for v in reversed(order):
            u, e = previous[v]
            if u is None:
                if divergence[v] % 5:
                    feasible = False
                    break
                continue
            x = divergence[v] if edges[e] == (u, v) else -divergence[v]
            flow[e] = x % 5
            if flow[e] == 0:
                feasible = False
                break
            divergence[u] += divergence[v]
        if feasible:
            yield tuple(flow)


def petersen():
    return ([(i, (i + 1) % 5) for i in range(5)]
            + [(i, i + 5) for i in range(5)]
            + [(i + 5, (i + 2) % 5 + 5) for i in range(5)])


def matching_pair_cycles(n, edges, matching, other):
    """Return oriented cycles in the symmetric difference of two matchings."""
    for selected in (matching, other):
        assert all(sum(v in edges[e] for e in selected) == 1 for v in range(n))
    remaining = set(matching ^ other)
    adjacency = [[] for _ in range(n)]
    for e in remaining:
        u, v = edges[e]
        adjacency[u].append((v, e, 1))
        adjacency[v].append((u, e, -1))
    cycles = []
    while remaining:
        first = min(remaining)
        start = u = edges[first][0]
        cycle = []
        while True:
            v, e, sign = next(step for step in adjacency[u] if step[1] in remaining)
            remaining.remove(e)
            cycle.append((e, sign))
            u = v
            if u == start:
                break
        assert len(cycle) % 2 == 0
        cycles.append(cycle)
    return cycles


def verify_matching_pair_reduction(name, n, edges):
    matchings = [set(es) for es in combinations(range(len(edges)), n // 2)
                 if all(sum(v in edges[e] for e in es) == 1 for v in range(n))]
    checked = 0
    best_core = n
    for matching, other in product(matchings, repeat=2):
        cycles = matching_pair_cycles(n, edges, matching, other)
        b = [0 if e in matching - other else
             -2 if e in matching & other else
             -1 if e in other - matching else 1 for e in range(len(edges))]
        assert all(sum(b[e] for e, ends in enumerate(edges) if v in ends) == 0
                   for v in range(n))
        branches = sum(sum(b[e] != 0 for e, ends in enumerate(edges) if v in ends) == 3
                       for v in range(n))
        assert branches == 2 * len(matching & other)
        best_core = min(best_core, branches)
        for choices in product((-1, 1), repeat=len(cycles)):
            a = [0] * len(edges)
            for cycle, choice in zip(cycles, choices):
                for e, sign in cycle:
                    a[e] = 2 * choice * sign
            assert {e for e, value in enumerate(a) if value} == matching ^ other
            assert {e for e, value in enumerate(b) if value == 0} == matching - other
            divergence = [0] * (2 * n)
            for e, (u, v) in enumerate(edges):
                x0, x1 = (a[e] + b[e]) % 5, (a[e] - b[e]) % 5
                assert x0 and x1 and (a[e]**2 - b[e]**2) % 5
                divergence[2*u] += x0
                divergence[2*v+1] -= x0
                divergence[2*u+1] += x1
                divergence[2*v] -= x1
            assert all(value % 5 == 0 for value in divergence)
            checked += 1
    assert 5 * best_core <= n
    print(name, ':', checked, 'matching-pair cover flows checked; smallest signed core', best_core)


def verify_graph(name, n, edges, expected):
    by_color = Counter(tuple(magnitude(x) for x in flow)
                       for flow in enumerate_flows(n, edges))
    total = 0
    first = None
    for colors in product((1, 2), repeat=len(edges)):
        size, flow = section(n, edges, colors)
        assert size == by_color[colors], (name, colors, size, by_color[colors])
        total += size
        if first is None and size:
            first = colors, flow
    assert total == sum(by_color.values()) == expected
    print(name, ':', len(by_color), 'nonzero magnitude sections;', total, 'flows')
    if first:
        print('  example magnitudes:', first[0])
        print('  example residues:  ', first[1])


def verify_odd_cycle_gates():
    """Compare direct cycle flows with the analytic gate factorization."""
    states = range(1, 5)

    def gate(a, b, c, d):
        return int((a+b-c-d) % 5 == 0 and a != c)

    def direct(s, a, c, modulus=5):
        ports = [s]
        for x, y in zip(a, c):
            ports.extend((x, -y))
        count = 0
        for initial in range(1, modulus):
            value = initial
            for port in ports:
                value = (value-port) % modulus
                if not value:
                    break
            else:
                count += value == initial
        return count

    def factored(s, a, c):
        r = len(c)
        total = 0
        for latent in product(states, repeat=r+1):
            u, v = latent[:-1], latent[-1]
            value = int((u[-1]+v-c[-1]) % 5 == 0)
            for i in range(r-1, 0, -1):
                value *= gate(a[i], u[i-1], u[i], c[i-1])
            total += value * gate(a[0], s, u[0], v)
        return total

    # Check B² and its exact rational inverse on each charge sector.
    for charge in range(5):
        pairs = [(a, b) for a, b in product(states, repeat=2)
                 if (a+b) % 5 == charge]
        k = len(pairs)
        matrix = [[gate(a, b, c, d) for c, d in pairs] for a, b in pairs]
        for i, j in product(range(k), repeat=2):
            assert sum(matrix[i][t]*matrix[t][j] for t in range(k)) == (i == j)+k-2
            # (k-1)B^{-1}=J-(k-1)I, avoiding floating-point arithmetic.
            inverse_product = sum(matrix[i][t]*(1-(k-1)*(t == j)) for t in range(k))
            assert inverse_product == (k-1)*(i == j)
    for r in (1, 2):
        checked = 0
        for ports in product(states, repeat=2*r+1):
            s, a, c = ports[0], ports[1:r+1], ports[r+1:]
            assert direct(s, a, c) == factored(s, a, c)
            checked += 1
        print('odd cycle', 2*r+1, ':', checked, 'boundary counts match the injective gate factorization')
    for r, expected_minimum in ((2, 2), (3, 6)):
        row_sums = [sum(direct(outputs[0], outputs[1:], inputs)
                        for inputs in product(states, repeat=r))
                    for outputs in product(states, repeat=r+1)]
        assert all(total >= 2**(r-1) for total in row_sums)
        assert min(row_sums) == expected_minimum
        print('odd cycle', 2*r+1, ':', len(row_sums),
              'nonzero output rows; minimum row sum', min(row_sums))
    # The output-coverage assertion genuinely uses the five-state group.
    # This is one exact Z/4Z row, not a conjecture about all order-four groups.
    assert sum(direct(1, (1, 3), inputs, modulus=4)
               for inputs in product(range(1, 4), repeat=2)) == 0
    print('Z/4Z five-cycle control: output row (1, 1, 3) vanishes')


def verify_balanced_cut_exchange():
    """Check both proved residual branches on the existing 12-vertex control."""
    from residual_repair import EDGES

    n = 12
    full = (1 << n) - 1
    masks = range(full + 1)
    internal = [sum(bool(S >> u & 1 and S >> v & 1) for u, v in EDGES)
                for S in masks]
    cuts = [3*S.bit_count() - 2*internal[S] for S in masks]
    assert all(u != v for u, v in EDGES)
    assert all(sum(v in edge for edge in EDGES) == 3 for v in range(n))
    assert min(cuts[1:full]) == 3

    def residual(P):
        return [7*S.bit_count() - 5*(P & S).bit_count() - 3*internal[S]
                for S in masks]

    def mask(vertices):
        return sum(1 << v for v in vertices)

    P = mask((0, 1, 2, 3, 8))
    sigma = residual(P)
    assert min(sigma) == 0 and P.bit_count() < n//2
    minima = {v: min(sigma[S] for S in masks if S >> v & 1)
              for v in range(n) if not P >> v & 1}
    assert all(m < 5 for m in minima.values())  # Inclusionwise maximal.
    for v, m, expected_R, expected_swaps in (
            (4, 4, (0, 1, 2, 4, 8, 9), {0, 1, 2, 8}),
            (5, 3, (1, 2, 3, 5, 8), {2, 8})):
        assert minima[v] == m
        R = full
        for S in masks:
            if S >> v & 1 and sigma[S] == m:
                R &= S
        assert R == mask(expected_R) and sigma[R] == m
        good = {p for p in range(n) if P >> p & 1
                and min(residual((P ^ (1 << p)) | (1 << v))) >= 0}
        assert good == expected_swaps
        if m == 4:
            assert good == {p for p in range(n) if P & R & (1 << p)}
            continue
        candidates = [D for D in masks if D and D & ~(R ^ (1 << v)) == 0
                      and sigma[R ^ D] == 4]
        pieces = [D for D in candidates
                  if not any(D != E and D & E == D for E in candidates)]
        assert set(pieces) == {mask((1,)), mask((3,))}
        assert all(not any((D >> u & 1 and E >> w & 1) or
                           (D >> w & 1 and E >> u & 1) for u, w in EDGES)
                   for D, E in combinations(pieces, 2))
        Q = R
        for D in pieces:
            Q &= ~D
        assert Q == mask((2, 5, 8)) and sigma[Q] == 3 + len(pieces)
        a = sum(bool((Q >> u & 1 and not R >> w & 1) or
                     (Q >> w & 1 and not R >> u & 1)) for u, w in EDGES)
        for D in pieces:
            edges_to_Q = sum(bool((D >> u & 1 and Q >> w & 1) or
                                  (D >> w & 1 and Q >> u & 1)) for u, w in EDGES)
            assert sigma[D] == 3*edges_to_Q - 1 >= 2
        assert len(pieces) - sum(sigma[D] for D in pieces) == (
            5*((Q & ~P).bit_count() - (Q & P).bit_count()) - 6 + 3*a)
        assert good == {p for p in range(n) if P & Q & (1 << p)}
    print('balanced cut exchange: residual-three and residual-four branches verified on the 12-vertex control')


def verify_variational_section():
    """Exact electrical bisection minima on the existing Petersen control."""
    n = 10
    edges = petersen()
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    # L^+ = (4I+A)/10 - 7J/100. Verify the inverse on the zero-sum space.
    Q = [[Fraction(4*(u == v) + (v in adj[u]), 10) - Fraction(7, 100)
          for v in range(n)] for u in range(n)]
    assert all(sum(row) == 0 for row in Q)
    for u in range(n):
        for v in range(n):
            assert 3*Q[u][v] - sum(Q[z][v] for z in adj[u]) == (
                (u == v) - Fraction(1, n))
    assert all(Q[u][u] + Q[v][v] - 2*Q[u][v] == Fraction(3, 5)
               for u, v in edges)
    best = None
    minimizers = []
    for plus in combinations(range(n), n//2):
        b = [1 if v in plus else -1 for v in range(n)]
        theta = [sum(Q[u][v]*b[v] for v in range(n)) for u in range(n)]
        energy = sum(b[v]*theta[v] for v in range(n))
        j = [theta[u] - theta[v] for u, v in edges]
        assert sum(x*x for x in j) == energy
        if best is None or energy < best:
            best, minimizers = energy, []
        if energy == best:
            minimizers.append((b, j))
    assert best == Fraction(13, 5) and len(minimizers) == 60
    for b, j in minimizers:
        assert max(map(abs, j)) == Fraction(3, 5)
        degree = [0]*n
        parent = list(range(n))

        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v

        for (u, v), value in zip(edges, j):
            if abs(value) <= Fraction(1, 2):
                continue
            assert b[u] == (1 if value > 0 else -1) and b[v] == -b[u]
            degree[u] += 1
            degree[v] += 1
            a, z = find(u), find(v)
            assert a != z
            parent[a] = z
        assert max(degree) <= 2
        for S in range(1 << n):
            cut = sum(bool(S >> u & 1) != bool(S >> v & 1) for u, v in edges)
            charge = sum(b[v] for v in range(n) if S >> v & 1)
            assert 5*abs(charge) <= 3*cut
    print('variational section: Petersen 60 exact minima, energy 13/5, high-current paths')


def main():
    # Local factorization has exactly 12 states; no nonzero valid triple
    # is lost when choosing the repeated value and its minority port.
    triples = [s for s in product(range(1, 5), repeat=3) if sum(s) % 5 == 0]
    factored = set()
    for a in range(1, 5):
        for minority in range(3):
            s = [a] * 3
            s[minority] = (-2*a) % 5
            factored.add(tuple(s))
    assert len(triples) == 12 and set(triples) == factored
    verify_odd_cycle_gates()
    verify_balanced_cut_exchange()
    verify_variational_section()
    verify_graph('three parallel edges', 2, [(0, 1)] * 3, 12)
    verify_graph('K4', 4, [(u, v) for u in range(4) for v in range(u+1, 4)], 24)
    verify_graph('Petersen', 10, petersen(), 240)
    verify_matching_pair_reduction('K4', 4, [(u, v) for u in range(4) for v in range(u+1, 4)])
    verify_matching_pair_reduction('Petersen', 10, petersen())
    # A bridged cubic multigraph is outside the conjecture's hypotheses.
    # It has nonzero local factors, but every global section vanishes.
    bridged = [(0, 1)] * 2 + [(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)] + [(4, 5)] * 2
    verify_graph('bridged cubic control', 6, bridged, 0)


if __name__ == '__main__':
    main()

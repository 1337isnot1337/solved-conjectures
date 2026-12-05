"""Exact checks for the zero-star transform, using no external packages."""

from collections import Counter
from itertools import combinations, product


def cubic_klein_profiles(n, edges):
    """Enumerate the Klein cycle space by its fundamental circuits."""
    incident = [[] for _ in range(n)]
    for index, (u, v) in enumerate(edges):
        incident[u].append(index)
        incident[v].append(index)
    assert all(len(star) == 3 for star in incident)
    parents = {0: (None, None)}
    order = [0]
    for u in order:
        for edge in incident[u]:
            v, w = edges[edge]
            child = v if w == u else w
            if child not in parents:
                parents[child] = (u, edge)
                order.append(child)
    assert len(order) == n
    tree = {edge for _, edge in parents.values()}
    chords = [edge for edge in range(len(edges)) if edge not in tree]
    profiles = Counter()
    signed_site_masses = [Counter() for _ in range(n)]
    for chord_values in product(range(4), repeat=len(chords)):
        values = [0] * len(edges)
        residual = [0] * n
        for edge, value in zip(chords, chord_values):
            u, v = edges[edge]
            values[edge] = value
            residual[u] ^= value
            residual[v] ^= value
        for v in reversed(order[1:]):
            u, edge = parents[v]
            values[edge] = residual[v]
            residual[u] ^= residual[v]
        assert residual[0] == 0
        degrees = [sum(values[edge] != 0 for edge in star) for star in incident]
        assert set(degrees) <= {0, 2, 3}
        zero_sites = sum(1 << v for v in range(n) if degrees[v] == 0)
        occupied = [v for v in range(n) if degrees[v]]
        seen = set()
        components = 0
        for start in occupied:
            if start in seen:
                continue
            components += 1
            stack = [start]
            seen.add(start)
            while stack:
                u = stack.pop()
                for edge in incident[u]:
                    v, w = edges[edge]
                    other = v if w == u else w
                    if values[edge] and other not in seen:
                        seen.add(other)
                        stack.append(other)
        t = degrees.count(3)
        assert t % 2 == 0
        profiles[zero_sites, t, components] += 1
        signed_weight = (-3) ** zero_sites.bit_count() * 5 ** (t // 2)
        for site, degree in enumerate(degrees):
            signed_site_masses[site][degree] += signed_weight
    total_mass = sum(signed_site_masses[0].values())
    for mass in signed_site_masses:
        assert [16 * mass[d] for d in (0, 2, 3)] == [3*total_mass, 3*total_mass, 10*total_mass]
    return profiles


def independent_flow_counts(n, edges, vertex_sets):
    """Inclusion–exclusion over allowed edge subsets, coalescing marked sites."""
    counts = {vertices: 0 for vertices in vertex_sets}
    partitions = Counter()
    for mask in range(1 << len(edges)):
        parts = list(range(n))
        for edge, (u, v) in enumerate(edges):
            if (mask >> edge) & 1 and parts[u] != parts[v]:
                a, b = sorted((parts[u], parts[v]))
                parts = [a if label == b else label for label in parts]
        rank = mask.bit_count() - n + len(set(parts))
        signed = (-1) ** (len(edges) - mask.bit_count()) * 5**rank
        partitions[tuple(parts)] += signed
    for parts, signed in partitions.items():
        for vertices in vertex_sets:
            rank_gain = len(vertices) - len({parts[v] for v in vertices})
            counts[vertices] += signed * 5**rank_gain
    return counts


def hybrid_counts(n, edges):
    """Enumerate current triples locally, also recording each shared role."""
    allowed = {}
    for repeated in range(1, 5):
        for bad, exceptional in ((0, -2 * repeated % 5), (1, 2 * repeated % 5)):
            for position in range(3):
                row = [repeated] * 3
                row[position] = exceptional
                allowed[tuple(row)] = bad, position
    stars = [[] for _ in range(n)]
    for edge, (u, v) in enumerate(edges):
        stars[u].append((edge, 1))
        stars[v].append((edge, -1))
    # Process sites in connected order. The same site also enforces
    # writethrough on a parallel edge via its already assigned value.
    order = [0]
    for u in order:
        for edge, _ in stars[u]:
            v, w = edges[edge]
            other = v if w == u else w
            if other not in order:
                order.append(other)
    values = [0] * len(edges)
    exceptional_edge = [-1] * n
    counts = Counter()
    equal_roles = Counter()
    low_cuts = {}
    for mask in range(1 << n):
        boundary = [(e, 1 if mask >> u & 1 else -1)
                    for e, (u, v) in enumerate(edges) if (mask >> u ^ mask >> v) & 1]
        if len(boundary) <= 5:
            low_cuts[mask] = boundary
    inverse_balanced = Counter()

    def visit(index, defects):
        if index == n:
            counts[defects] += 1
            if defects == 0:
                inverses = [0, 1, 3, 2, 4]
                for mask, boundary in low_cuts.items():
                    if sum(sign * inverses[values[e]] for e, sign in boundary) % 5 == 0:
                        inverse_balanced[mask] += 1
                for edge, (u, v) in enumerate(edges):
                    if (exceptional_edge[u] == edge) == (exceptional_edge[v] == edge):
                        equal_roles[edge] += 1
            return
        site = order[index]
        star = stars[site]
        for row, (bad, exceptional) in allowed.items():
            if any(values[e] and (values[e] * sign) % 5 != current
                   for current, (e, sign) in zip(row, star)):
                continue
            fresh = [e for e, _ in star if not values[e]]
            for current, (e, sign) in zip(row, star):
                values[e] = (sign * current) % 5
            exceptional_edge[site] = star[exceptional][0]
            visit(index + 1, defects | (bad << site))
            for e in fresh:
                values[e] = 0

    visit(0, 0)
    for mask in low_cuts:
        assert counts[mask] == inverse_balanced[mask]
    if len(set(tuple(sorted(e)) for e in edges)) == len(edges):
        for edge, (u, v) in enumerate(edges):
            assert counts[(1 << u) | (1 << v)] == equal_roles[edge]
    return counts


def proper_four_colorings(n, edges):
    available = [15] * n

    def visit(index):
        if index == len(edges):
            return 1
        u, v = edges[index]
        choices = available[u] & available[v]
        total = 0
        while choices:
            bit = choices & -choices
            choices -= bit
            available[u] ^= bit
            available[v] ^= bit
            total += visit(index + 1)
            available[u] ^= bit
            available[v] ^= bit
        return total

    return visit(0)


def check_hybrids(name, n, edges, profiles):
    counts = hybrid_counts(n, edges)
    grouped = Counter()
    for defects, frequency in counts.items():
        grouped[defects.bit_count()] += frequency
    assert grouped[1] == 0
    assert all(grouped[j] == grouped[n - j] for j in range(n + 1))
    assert sum(grouped.values()) == proper_four_colorings(n, edges)
    coefficients = Counter()
    for (zero_stars, t, _), amount in profiles.items():
        coefficients[t // 2] += amount * (-3) ** zero_stars.bit_count()
    # Both expressions have degree at most n in s. Test enough distinct
    # integral arguments, including ones outside the positive interval.
    for s in range(n + 1):
        left = sum(a * (1 + s*s)**j for j, a in coefficients.items())
        right = sum(a * (2+s)**(n-j) * (2-s)**j for j, a in grouped.items())
        assert 2**n * left == right
    end = sum(a * 5**j for j, a in coefficients.items())
    derivative = sum(j*a * 5**(j-1) for j, a in coefficients.items() if j)
    assert 16*derivative == n*end
    second = sum(j*(j-1)*a * 5**(j-2) for j, a in coefficients.items() if j >= 2)
    assert 256*second == 2**n * (n*(n-3)*grouped[0] + 2*grouped[2])
    if name == "Petersen":
        # On the outer path 4-0-1-2 suppress the two middle vertices.
        rest = [(u-2, v-2) for u, v in edges if min(u, v) >= 2]
        rest += [(4-2, 5-2), (2-2, 6-2)]
        deleted = independent_flow_counts(8, rest, [()])[()]
        defects = counts[(1 << 4) | (1 << 2)]
        assert (deleted, defects) == (144, 32)
        assert (4*defects - deleted) % 5
    assert (16*coefficients[0] - (16 - 5*n)*end) % 25 == 0
    for k in (2, 3, 4, 5, 7):
        retained = sum(16*(k - 1 - j)*a*5**j
                       for j, a in coefficients.items() if j <= k-2)
        assert ((16*(k-1) - 5*n)*end - retained) % (5**k) == 0
    print(f"{name}: {sum(grouped.values())} hybrid rows, "
          f"minimum reciprocal sites {min(grouped)}")


def check(name, n, edges, *, all_minors=False):
    profiles = cubic_klein_profiles(n, edges)
    check_hybrids(name, n, edges, profiles)
    subsets = [group for size in range(n + 1 if all_minors else 3)
               for group in combinations(range(n), size)]
    if not all_minors:
        subsets.extend([tuple(range(0, n, 2)), tuple(range(n))])
    counts = independent_flow_counts(n, edges, subsets)
    for vertices, flow_count in counts.items():
        mask = sum(1 << v for v in vertices)
        size = len(vertices)
        derivative = sum(amount * (-3) ** (star.bit_count() - size) * 5 ** (t // 2)
                         for (star, t, _), amount in profiles.items()
                         if star & mask == mask)
        assert 16**size * derivative == (-1)**size * 2**n * flow_count

        if n >= 4 and size <= 1:
            connected = sum(amount * (-1) ** (t // 2)
                            for (star, t, components), amount in profiles.items()
                            if star == mask and components == 1)
            assert connected % 3 == 0
            assert (2**n * (counts[()] // 3) - (-1)**size * (connected // 3)) % 3 == 0

    k = 1
    while 5**k <= 3 ** (n // 2 - 1):
        k += 1
    low_branching = sum(amount * (-3) ** star.bit_count() * 5 ** (t // 2)
                        for (star, t, _), amount in profiles.items() if t < 2*k)
    modulo = 5**k
    recovered = (low_branching * pow(12 * 2**n, -1, modulo)) % modulo
    assert 12 * recovered == counts[()]
    if name == "Petersen":
        modes = {}
        for degree in (0, 2):
            modes[degree] = sum(amount * (-3) ** star.bit_count()
                                for (star, t, _), amount in profiles.items() if t == degree)
        assert modes[0] % 5 == 0
        theta_residue = (modes[0] // 5 + modes[2]) % 5
        assert theta_residue == (2**n * (counts[()] // 5)) % 5 != 0
        print(f"Petersen circuit sum {modes[0]}, theta sum {modes[2]}, "
              f"second residue {theta_residue}")
    if counts[()] == 0:
        assert all(counts[(v,)] == 0 for v in range(n))
        assert sum(counts[pair] for pair in combinations(range(n), 2)) > 0
    print(f"{name}: {counts[()]} five-flows, {len(counts)} marked sets, "
          f"precision {modulo}, branch cutoff {2*(k-1)}")


def check_ladder_projector():
    # Two directed rail currents and an independent rung current. Conservation
    # fixes the rung, which must be nonzero.
    states = list(product(range(1, 5), repeat=2))
    transfer = [[int((a + b - c - d) % 5 == 0 and a != c)
                 for c, d in states] for a, b in states]
    power = [[int(i == j) for j in range(16)] for i in range(16)]
    powers = {}
    for r in range(1, 11):
        power = [[sum(power[i][k] * transfer[k][j] for k in range(16))
                  for j in range(16)] for i in range(16)]
        trace = sum(power[i][i] for i in range(16))
        assert trace == 3**r + 4 * 2**r + 11 * (-1)**r
        if r in (4, 5, 6):
            powers[r] = power
    # The top eigenspace in directed-current coordinates is supported on
    # opposite currents and has four equally weighted entries.
    for i, (a, b) in enumerate(states):
        for j, (c, d) in enumerate(states):
            numerator = powers[6][i][j] - powers[5][i][j] - 2 * powers[4][i][j]
            assert numerator == 81 * int((a + b) % 5 == (c + d) % 5 == 0)
    print("Length-4 to length-10 prism moments and all 256 projector entries passed")


def check_positive_tensor_obstruction():
    for r in (2, 3, 4):
        necklace = [(2*i, 2*i+1) for i in range(r)] * 2
        necklace += [(2*i+1, (2*i+2) % (2*r)) for i in range(r)]
        rungs = [(2*i, 2*i+1) for i in range(r)]
        rails = [(2*i+j, 2*i+j+2) for i in range(r-1) for j in (0, 1)]
        open_ladder = rungs + rails
        ordinary = open_ladder + [(2*r-2, 0), (2*r-1, 1)]
        twisted = open_ladder + [(2*r-2, 1), (2*r-1, 0)]
        first, second, third = (
            independent_flow_counts(2*r, edges, [()])[()]
            for edges in (necklace, ordinary, twisted)
        )
        assert first == 4 * 3**r
        assert second - third == 12 * (-1)**r
        print(f"Length {r}: double-edge ring {first}, prism {second}, twisted {third}")


def main():
    check_ladder_projector()
    check_positive_tensor_obstruction()
    check("three parallel edges", 2, [(0, 1)] * 3, all_minors=True)
    check("tetrahedron", 4, list(combinations(range(4), 2)), all_minors=True)
    check("K3,3", 6, list(product(range(3), range(3, 6))), all_minors=True)
    check("cube", 8, [(u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < (u ^ bit)])
    petersen = [(i, (i+1) % 5) for i in range(5)]
    petersen += [(5+i, 5+(i+2) % 5) for i in range(5)] + [(i, i+5) for i in range(5)]
    check("Petersen", 10, petersen)
    halves = [pair for pair in combinations(range(4), 2) if pair != (0, 1)]
    halves.extend([(0, 4), (1, 4)])
    check("two subdivided tetrahedra joined by a bridge", 10,
          halves + [(u+5, v+5) for u, v in halves] + [(4, 9)])


if __name__ == "__main__":
    main()

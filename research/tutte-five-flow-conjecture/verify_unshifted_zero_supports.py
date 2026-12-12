"""Compare physical centers, parity joins and Klein-flow zero sets on two-ring factors."""

from collections import Counter
from itertools import product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def subsets(mask):
    subset = mask
    while True:
        yield subset
        if not subset:
            return
        subset = (subset - 1) & mask


def oriented_circuits(mask, edges, incident):
    """Split an even subgraph into cycles, recording the two possible orientations."""
    circuits = []
    while mask:
        first = mask & -mask
        vertex = edges[first][0]
        forward = reverse = 0
        edge = first
        while edge:
            a, b = edges[edge]
            if vertex == a:
                forward |= edge
                vertex = b
            else:
                reverse |= edge
                vertex = a
            mask ^= edge
            edge = mask & incident[vertex]
            assert edge.bit_count() <= 1
        circuits.append((forward, reverse))
    return circuits


def check_localized_lifts(edges, incident, even, n):
    """Compare the binary clauses with signed physical flows for one shifted pentagon."""
    from verify_klein_sheet_decompositions import two_sat

    all_edges = sum(edges)
    outer = (1 << n) - 1
    oriented = {s: oriented_circuits(s, edges, incident) for s in even}
    counts = Counter()
    for first in even:
        for second in even:
            zeros = all_edges & ~(first | second)
            if zeros.bit_count() != 1 or not zeros & outer:
                continue
            terms = {edge: [] for edge in edges}
            for multiplier, support in ((1, first), (2, second)):
                offset = 0 if multiplier == 1 else len(oriented[first])
                for index, (forward, reverse) in enumerate(oriented[support], offset):
                    for edge in bits(forward | reverse):
                        terms[edge].append((index, multiplier if forward & edge else -multiplier))
            number = len(oriented[first]) + len(oriented[second])
            for shift in range(1, 5):
                clauses = []
                for edge, uses in terms.items():
                    for signs in product((0, 1), repeat=len(uses)):
                        value = sum(c * (1 - 2*s) for (_, c), s in zip(uses, signs))
                        if (value + (shift if edge & outer else 0)) % 5 == 0:
                            assert uses
                            literals = [2*i + (1-s) for (i, _), s in zip(uses, signs)]
                            clauses.append((literals[0], literals[-1]))
                feasible = two_sat(number, clauses)
                direct = False
                for fwd1, fwd2 in product(product(*oriented[first]), product(*oriented[second])):
                    pos1, pos2 = sum(fwd1), sum(fwd2)
                    currents = []
                    for e in edges:
                        a = int(bool(pos1 & e)) - int(bool((first ^ pos1) & e))
                        b = int(bool(pos2 & e)) - int(bool((second ^ pos2) & e))
                        currents.append((a + 2*b + (shift if outer & e else 0)) % 5)
                    if all(currents):
                        direct = True
                        break
                assert feasible == direct
                counts[feasible] += 1
    assert counts[True] > 0
    print(f"Petersen one-zero lifts: {sum(counts.values())} shift tests, {counts[True]} feasible")
    a = (1, 0, 1, 0, 1, 1, 0, -1, 0, 1, 0, 1, -1, 1, -1)
    b = (0, 1, 1, 0, 1, 1, 1, 0, -1, 0, 1, -1, 0, 1, -1)
    for row in (a, b):
        net = [0] * len(incident)
        for (u, v), value in zip(edges.values(), row):
            net[u] += value
            net[v] -= value
        assert not any(net)
    y = tuple(x + 2*z for x, z in zip(a, b))
    assert y == (1, 2, 3, 0, 3, 3, 2, -1, -2, 1, 2, -1, -1, 3, -3)
    assert all((value + int(i < n)) % 5 for i, value in enumerate(y))


def check(n, inner_step):
    rings = [list(range(n)), [n + (i * inner_step) % n for i in range(n)]]
    rim_edges = [(ring[i], ring[(i + 1) % n]) for ring in rings for i in range(n)]
    pairs = rim_edges + [(i, i + n) for i in range(n)]
    edges = {1 << i: pair for i, pair in enumerate(pairs)}
    incident = [0] * (2 * n)
    for edge, (a, b) in edges.items():
        incident[a] |= edge
        incident[b] |= edge
    all_edges = sum(edges)
    factor = (1 << (2 * n)) - 1
    matching = all_edges ^ factor
    even = [s for s in subsets(all_edges) if all((s & star).bit_count() % 2 == 0
                                                   for star in incident)]
    # Enumerate the marks and centers directly by walking the physical factor circuits.
    centers = {}
    for marks in subsets(matching):
        patterns = []
        for index, ring in enumerate(rings):
            high = phase = 0
            for j, vertex in enumerate(ring):
                phase ^= int(not (incident[vertex] & marks))
                high |= phase << (index * n + j)
            if phase:
                break
            ring_mask = ((1 << n) - 1) << (index * n)
            patterns.append((high, high ^ ring_mask))
        else:
            centers[marks] = [sum(parts) for parts in product(*patterns)]

    total_data = 0
    all_zeros = set()
    for support in even:
        auxiliary = oriented_circuits(support, edges, incident)
        common = support & factor
        odd_edges = support ^ factor
        components = oriented_circuits(odd_edges, edges, incident)
        # A boundary mask for each contracted component, including isolated vertices.
        shores = []
        for forward, reverse in components:
            vertices = {v for edge in bits(forward | reverse) for v in edges[edge]}
            shores.append(vertices)
        shores.extend({v} for v, star in enumerate(incident) if not star & odd_edges)
        cuts = [(sum(e for e, (a, b) in edges.items() if (a in s) != (b in s)),
                 len(s) % 2) for s in shores]
        joins = {b for b in subsets(common)
                 if all((b & cut).bit_count() % 2 == parity for cut, parity in cuts)}
        klein = {all_edges & ~(odd_edges | other) for other in even
                 if (odd_edges | other) & matching == matching}
        assert klein == joins
        for choices in product(*auxiliary):
            positive = sum(choices) & common
            defects = Counter()
            for marks in subsets(matching & support):
                for high in centers.get(marks, ()):
                    # On a common edge only the (center 2, positive) and
                    # (center 3, negative) sheet columns have zero after fusion.
                    bad = (positive & ~high) | ((common ^ positive) & high)
                    defects[bad] += 1
            assert set(defects) == joins
            assert all(count == 2 ** len(components) for count in defects.values())
            total_data += sum(defects.values())
        all_zeros.update(joins)
    if (n, inner_step) == (5, 2):
        check_localized_lifts(edges, incident, even, n)
    return len(even), total_data, len(all_zeros), min(b.bit_count() for b in all_zeros)


if __name__ == "__main__":
    for name, n, step, colorable in (("triangular prism", 3, 1, True),
                                      ("cube", 4, 1, True),
                                      ("Petersen graph", 5, 2, False)):
        supports, data, distinct, minimum = check(n, step)
        assert (minimum == 0) == colorable
        print(f"{name}: {supports} auxiliary supports, {data} mark/phase/orientation "
              f"choices, {distinct} distinct zero sets, minimum {minimum}")

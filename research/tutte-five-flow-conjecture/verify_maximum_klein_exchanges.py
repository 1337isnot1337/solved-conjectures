"""Check cut recovery, multicolor exchanges and the quotient divergence dimension."""

from functools import lru_cache
from itertools import permutations, product

from verify_marked_four_flow_quotient import cycle_space
from verify_zero_orientation_bond_risks import integer_rows


def rank(rows):
    basis = {}
    for source in rows:
        row = [x % 5 for x in source]
        for j in sorted(basis):
            if row[j]:
                row = [(x - row[j] * y) % 5 for x, y in zip(row, basis[j])]
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is not None:
            basis[pivot] = [x * pow(row[pivot], -1, 5) % 5 for x in row]
    return len(basis)


def pack_for_zero_edges(n, edges, zero, colors):
    allowed = zero | colors
    zlist = [i for i in range(len(edges)) if zero >> i & 1]
    cuts = {i: set() for i in zlist}
    for s in range(1, 1 << n, 2):
        cut = sum(1 << i for i, (u, v) in enumerate(edges) if (s >> u ^ s >> v) & 1)
        z = cut & zero
        if z.bit_count() == 1 and cut & ~allowed == 0:
            cuts[z.bit_length() - 1].add(cut)

    def choose(requests, once, twice):
        if not requests:
            return True
        i = requests[0]
        return any(choose(requests[1:], once | cut, twice | (once & cut))
                   for cut in cuts[i] if cut & twice == 0)

    assert choose(zlist * 2, 0, 0)


def check_row(n, edges, labels, optimal):
    m = len(edges)
    masks = [sum(1 << i for i, v in enumerate(labels) if v == color) for color in range(4)]
    zero = masks[0]
    words = cycle_space(n, edges)
    for color in (1, 2, 3):
        assert all((p & zero).bit_count() <= (p & masks[color]).bit_count() for p in words)
        pack_for_zero_edges(n, edges, zero, masks[color])
    if optimal:
        assert all((x | y).bit_count() <= m - zero.bit_count() for x, y in product(words, repeat=2))
    else:
        assert any(x | y == (1 << m) - 1 for x, y in product(words, repeat=2))

    # Compute the dimension independently in edge space and in site-divergence space.
    groups = []
    for color in (1, 2, 3):
        parts = [{v} for v in range(n)]
        for (u, v), c in zip(edges, labels):
            if c in (0, color):
                continue
            first = next(part for part in parts if u in part)
            second = next(part for part in parts if v in part)
            if first is not second:
                parts.remove(second)
                first.update(second)
        groups.extend(parts)
    occupied = [edge for edge, c in zip(edges, labels) if c]
    physical = [[int(u == v) - int(w == v) for u, w in occupied] for v in range(n)]
    projected = [[sum(physical[v][i] for v in part) for i in range(len(occupied))]
                 for part in groups]
    tricolor = {v for v in range(n) if all(c for edge, c in zip(edges, labels) if v in edge)}
    patterns = [[int(v in part) for v in sorted(tricolor)] for part in groups if len(part) > 1]
    invisible = rank(physical) - rank(projected)
    assert invisible == len(tricolor) - rank(patterns)

    if optimal:
        # Compute the actual change on every pair independently, including the overlap.
        for p, q in product(words, repeat=2):
            overlap = p & q
            expected = (p & masks[1]).bit_count() - (p & zero).bit_count()
            expected += (q & masks[2]).bit_count() - (q & zero).bit_count()
            expected += (overlap & (zero | masks[3])).bit_count()
            expected -= (overlap & (masks[1] | masks[2])).bit_count()
            after = sum((c ^ ((p >> i) & 1) ^ (2 * ((q >> i) & 1))) == 0
                        for i, c in enumerate(labels))
            assert after - zero.bit_count() == expected and expected >= 0
    return zero.bit_count(), len(words), invisible


def planted_fixture():
    # Four triangles are the odd segment circles. The original twelve-site
    # Hamilton cycle is retained and only its four missing links have color 3.
    edges, labels = [], []
    for j in range(4):
        u = 3 * j
        repeated = 1 if j % 2 == 0 else 2
        edges.extend([(u, u + 1), (u + 1, u + 2), (u + 2, u), (u + 2, (u + 3) % 12)])
        labels.extend([repeated, repeated, 3 ^ repeated, 3])
    return edges + [(1, 4), (7, 10)], labels + [0, 0]


def verify_four_sheets():
    edges = [(u, v) for u in range(4) for v in range(u + 1, 4)]
    # The triangle on sites 1,2,3 is occupied. The zero star branches at 0.
    m = (0, 0, 0, 1, -1, 1)
    candidates = tuple(integer_rows(4, edges, 4))
    count = 0
    for order in permutations((1, 2, 3)):
        cycle = (0,) + order + (0,)
        arcs = set(zip(cycle, cycle[1:]))
        h = tuple(int(edge in arcs) - int(edge[::-1] in arcs) for edge in edges)
        total = tuple(5 * x + y for x, y in zip(m, h))
        allowed = [row for row in candidates
                   if all((1 <= val * old <= 4) if old else (val in (0, direction))
                          for val, old, direction in zip(row, m, h))]

        @lru_cache(None)
        def decompose(rest, j):
            if j == 1:
                return (rest,) if rest in allowed else None
            for row in allowed:
                diff = tuple(a - b for a, b in zip(rest, row))
                if any(abs(value) > 4 * (j - 1) for value in diff):
                    continue
                tail = decompose(diff, j - 1)
                if tail is not None:
                    return (row,) + tail
            return None

        sheets = decompose(total, 4)
        assert sheets is not None
        assert all(sum(row[i] != 0 for row in sheets) == abs(h[i]) for i in range(3))
        count += 1
    return count


def heavy_path_charges(n, edges, row):
    """Classify paths by their cubic defects before summing any light current."""
    heavy_neighbors = [[] for _ in range(n)]
    incidences = [[] for _ in range(n)]
    for (u, v), x in zip(edges, row):
        incidences[u].append(x)
        incidences[v].append(-x)
        if abs(x) == 2:
            heavy_neighbors[u].append(v)
            heavy_neighbors[v].append(u)

    node = [-1] * n
    charges = []
    for v in range(n):
        if node[v] != -1:
            continue
        index = len(charges)
        vertices = [v]
        node[v] = index
        for u in vertices:
            for w in heavy_neighbors[u]:
                if node[w] == -1:
                    node[w] = index
                    vertices.append(w)
        ends = [u for u in vertices if len(heavy_neighbors[u]) == 1]
        defects = sum(abs(sum(incidences[u])) == 5 for u in vertices)
        charge = 0
        if defects % 2:
            assert len(ends) == 2
            signs = [next(x for x in incidences[u] if abs(x) == 1) for u in ends]
            assert signs[0] == signs[1]
            charge = signs[0]
        assert sum(x for u in vertices for x in incidences[u] if abs(x) == 1) == 5 * charge
        charges.append(charge)
    return node, charges


def verify_saturated_row_lifts(n, edges):
    def canonical(row):
        return tuple((x + 2) % 5 - 2 for x in row)

    small = {canonical(row) for row in integer_rows(n, edges, 3)}
    components = {}
    for lift in integer_rows(n, edges, 4):
        row = canonical(lift)
        if row not in components:
            components[row] = heavy_path_charges(n, edges, row)
        node, charges = components[row]
        routed = [0] * len(charges)
        for (u, v), actual, residue in zip(edges, lift, row):
            if abs(actual) == 4:
                routed[node[u]] += residue
                routed[node[v]] -= residue
        assert routed == charges
        assert (not any(charges)) == (row in small)

    assert len(components) == 5 ** (len(edges) - n + 1)
    both_fail = sum(row not in small and canonical(2 * x for x in row) not in small
                    for row in components)
    assert both_fail > 0
    return len(components), len(small), both_fail


def verify_private_star_repair():
    # Each bank has two light ports at each end and one at its central defect.
    owners = (0, 0, 1, 2, 2)
    singleton = 6
    count = 0
    for sign, left, right in product((-1, 1), range(5), range(5)):
        wires = []
        for base, charge, selected in ((0, sign, left), (3, -sign, right)):
            for leaf in (base, base + 2):
                wires.append((leaf, base + 1, -2 * charge))
            for port, owner in enumerate(owners):
                end = singleton if port == selected else None
                wires.append((base + owner, end, charge))
        wires.append((singleton, None, 0))  # The private zero to the other middle bank.

        def divergences(values):
            result = [0] * 7
            for (tail, head, _), value in zip(wires, values):
                result[tail] += value
                if head is not None:
                    result[head] -= value
            return result

        residues = [q for _, _, q in wires]
        assert all(d % 5 == 0 for d in divergences(residues))
        options = []
        for _, head, q in wires:
            if abs(q) == 2:
                options.append((q, q - 5 * (q // 2)))
            elif head == singleton:
                options.append((-4 * q,))
            else:
                options.append((q,))
        solutions = [values for values in product(*options) if not any(divergences(values))]
        assert len(solutions) == 1
        for (tail, head, q), value in zip(wires, solutions[0]):
            assert abs(value) <= 4 and (value - q) % 5 == 0
            assert (value % 4 == 0) == (tail == singleton or head == singleton)
            if head is None:
                assert value == q
        count += 1
    return count


if __name__ == "__main__":
    print("Branched zero star, verified four-sheet decompositions:", verify_four_sheets())
    print("Private star, conserved terminal and sign choices:", verify_private_star_repair())
    petersen = sorted((min(u, v), max(u, v)) for i in range(5) for u, v in
                      [(i, (i + 1) % 5), (5 + i, 5 + (i + 2) % 5), (i, 5 + i)])
    even = cycle_space(10, petersen)
    x, y = max(product(even, repeat=2), key=lambda pair: (pair[0] | pair[1]).bit_count())
    row = [((x >> i) & 1) | (2 * ((y >> i) & 1)) for i in range(len(petersen))]
    print("Petersen optimum (zeros, even sets, invisible dimension):", check_row(10, petersen, row, True))
    print("Petersen residues, four-liftable, obstructed at both scales:",
          verify_saturated_row_lifts(10, petersen))
    edges, row = planted_fixture()
    print("Hamiltonian local optimum:", check_row(12, edges, row, False))

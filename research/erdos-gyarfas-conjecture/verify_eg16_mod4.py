"""Local checks for the bipartite packing argument. Python standard library."""

from itertools import combinations


def allowed(n, i, j, d):
    """Test all cycles closing an external d-edge path on the n-cycle."""
    gap = (j - i) % n
    if gap % 2 != d % 2:
        return False
    arcs = [0] if not gap else [gap, n - gap]
    return all((d + t) % 4 or d + t >= n for t in arcs)


def check_double_contacts(n):
    pairs = [(i, j) for i, j in combinations(range(0, n, 2), 2) if allowed(n, i, j, 2)]
    # Two distinct vertices of the same color, with two contacts each.
    for a, b in combinations(pairs, 2):
        # Enumerate cycles using the two length-two ears and complementary
        # intervals on the base polygon. Coincident endpoints may meet directly.
        marks = sorted([(i, 0) for i in a] + [(j, 1) for j in b])
        forbidden = False
        for offset in (0, 1):
            seq = marks[offset:] + marks[:offset]
            if seq[0][1] == seq[1][1] or seq[2][1] == seq[3][1]:
                continue
            if seq[1][0] == seq[2][0] or seq[3][0] == seq[0][0]:
                continue
            length = 4 + (seq[1][0] - seq[0][0]) % n + (seq[3][0] - seq[2][0]) % n
            if length < n and not length % 4:
                forbidden = True
        assert forbidden, (n, a, b)
    return len(pairs) * (len(pairs) - 1) // 2


def layouts(n, vertices, ring=False):
    """Fill contact positions admitting every individual closing arc."""
    def extend(assigned):
        if len(assigned) == len(vertices):
            yield assigned
            return
        v = vertices[len(assigned)]
        for pos in range(n) if assigned else [0]:
            for u, lab in zip(vertices, assigned):
                distance = v - u
                if not allowed(n, lab, pos, distance + 2):
                    break
                if ring and not allowed(n, lab, pos, 8 - distance):
                    break
            else:
                yield from extend(assigned + [pos])
    yield from extend([])


def check_runs(n):
    assert not list(layouts(n, range(4)))
    for r in (3, 4):
        for vertices in combinations(range(6), r):
            for labels in layouts(n, vertices, ring=True):
                assert n == 12 and r == 3
                assert any(set(vertices) == {(j + i) % 6 for i in range(3)} for j in vertices)
    # On a hexagon with three consecutive contacts, a leaf off their
    # predecessor cannot have two contacts compatible with both routes.
    for labels in layouts(n, [1, 2, 3], ring=True):
        possible = [p for p in range(n) if all(
            allowed(n, p, lab, d + 3) and allowed(n, p, lab, 9 - d)
            for d, lab in enumerate(labels, 1))]
        assert len(possible) <= 1, (n, labels, possible)


def check_cage():
    # LCF shifts for the Tutte 12-cage, see https://mathworld.wolfram.com/Tutte12-Cage.html
    shifts = [17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11,
              -21, -57, 59, -17] * 7
    n = len(shifts)
    adj = [{(i - 1) % n, (i + 1) % n, (i + d) % n} for i, d in enumerate(shifts)]
    for v in range(n):
        assert len(adj[v]) == 3 and all(v in adj[u] and (v + u) % 2 for u in adj[v])

    cycles = []

    def extend(start, u, seen):
        for v in adj[u]:
            if v == start and seen.bit_count() > 2:
                assert seen.bit_count() == 12
                cycles.append(seen)
            if v > start and not (seen >> v) & 1 and seen.bit_count() < 12:
                extend(start, v, seen | (1 << v))

    for s in range(n):
        extend(s, s, 1 << s)
    assert cycles and len(cycles) == 2 * len(set(cycles))
    cycles = set(cycles)
    tested = 0
    for mask in cycles:
        outside = {v for v in range(n) if not (mask >> v) & 1}
        while outside:
            start = outside.pop()
            stack = [start]
            region = 0
            while stack:
                u = stack.pop()
                region |= 1 << u
                for v in adj[u] & outside:
                    stack.append(v)
                    outside.remove(v)
            if region.bit_count() > 1:
                assert any((c & region) == c for c in cycles)
                tested += 1
    print(f"Tutte 12-cage: {len(cycles)} shortest cycles and {tested} nonsingleton components.")


if __name__ == "__main__":
    total = 0
    for length in range(12, 49, 4):
        total += check_double_contacts(length)
        check_runs(length)
    print(f"{total} double-contact pairs and run and hexagon checks passed for lengths 12 to 48.")
    check_cage()

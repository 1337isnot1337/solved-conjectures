"""Check fixed-sector restoration of ternary matching holes. No dependencies.

Run python3 verify_ternary_triple_restoration.py. A directed ordinary edge has
one of the four odd currents -3,-1,1,3. A marked edge with sign j has current
-2j. The integer divergence prescribed at every vertex is five thirds of
the all-unit ordinary divergence. Every accepted solution is a physical
nowhere-zero modular five-flow.
"""

from collections import Counter, deque
from itertools import combinations, permutations, product
from math import comb


ODD = (-3, -1, 1, 3)


def divergence(n, edges, currents):
    result = [0] * n
    for (a, b), f in zip(edges, currents):
        result[a] += f
        result[b] -= f
    return result


def tree(n, edges):
    adjacent = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        adjacent[a].append((b, i))
        adjacent[b].append((a, i))
    parent = [None] * n
    parent[0] = (0, -1)
    order = [0]
    for a in order:
        for b, i in adjacent[a]:
            if parent[b] is None:
                parent[b] = (a, i)
                order.append(b)
    assert len(order) == n
    return parent, order


def validate_solution(n, ordinary, holes, signs, values, target):
    assert len(values) == len(ordinary) and all(f in ODD for f in values)
    total = divergence(n, ordinary + holes, values + [-2 * s for s in signs])
    assert total == target and all(d % 5 == 0 for d in total)


def cotree_test(n, ordinary, holes, signs, target):
    """Exhaust literal chord currents; the integer vertex equations force each tree edge."""
    parent, order = tree(n, ordinary)
    indices = {parent[v][1] for v in order[1:]}
    chords = [i for i in range(len(ordinary)) if i not in indices]
    demand = [d + 2 * j for d, j in zip(target, divergence(n, holes, signs))]
    for fixed in product(ODD, repeat=len(chords)):
        needed = demand.copy()
        values = [0] * len(ordinary)
        for i, f in zip(chords, fixed):
            a, b = ordinary[i]
            needed[a] -= f
            needed[b] += f
            values[i] = f
        for v in reversed(order[1:]):
            p, i = parent[v]
            f = needed[v] if ordinary[i][0] == v else -needed[v]
            if f not in ODD:
                break
            values[i] = f
            needed[p] += needed[v]
        else:
            assert needed[0] == 0
            validate_solution(n, ordinary, holes, signs, values, target)
            return True
    return False


def integral_test(n, ordinary, holes, signs, target, unit):
    """Route the integer flow z with f=-3+2z and recover a literal witness."""
    marked = divergence(n, holes, signs)
    twice = [d + 2 * j + 3 * h for d, j, h in zip(target, marked, unit)]
    assert not any(x % 2 for x in twice)
    source, sink = n, n + 1
    adj = [[] for _ in range(n + 2)]

    def arc(a, b, capacity):
        forward = [b, len(adj[b]), capacity]
        reverse = [a, len(adj[a]), 0]
        adj[a].append(forward)
        adj[b].append(reverse)
        return forward

    forward = [arc(a, b, 3) for a, b in ordinary]
    required = 0
    for v, x in enumerate(twice):
        if x > 0:
            arc(source, v, x // 2)
            required += x // 2
        elif x < 0:
            arc(v, sink, -x // 2)
    routed = 0
    while routed < required:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            v = queue.popleft()
            for i, (w, _, residual) in enumerate(adj[v]):
                if residual and w not in parent:
                    parent[w] = (v, i)
                    queue.append(w)
        if sink not in parent:
            return False
        path = []
        w = sink
        while w != source:
            v, i = parent[w]
            path.append(adj[v][i])
            w = v
        amount = min(e[2] for e in path)
        for edge in path:
            w, back, _ = edge
            edge[2] -= amount
            adj[w][back][2] += amount
        routed += amount
    validate_solution(n, ordinary, holes, signs, [3 - 2 * e[2] for e in forward], target)
    return True


def tree_cut_basis(n, edges):
    parent, order = tree(n, edges)
    vertices = [1 << v for v in range(n)]
    boundaries = [0] * n
    for i, (a, b) in enumerate(edges):
        boundaries[a] ^= 1 << i
        boundaries[b] ^= 1 << i
    for v in reversed(order[1:]):
        p, _ = parent[v]
        vertices[p] |= vertices[v]
        boundaries[p] ^= boundaries[v]
    return [(vertices[v], boundaries[v]) for v in order[1:]]


def small_cuts(n, edges, width):
    """Every rooted shore is the xor of the child subtrees at its crossed tree edges."""
    basis = tree_cut_basis(n, edges)
    for count in range(1, min(width, len(basis)) + 1):
        for parts in combinations(basis, count):
            shore = boundary = 0
            for sites, wires in parts:
                shore ^= sites
                boundary ^= wires
            if boundary.bit_count() <= width:
                yield shore, boundary


def sign_tests(n, ordinary, holes, exhaustive):
    unit = divergence(n, ordinary, [1] * len(ordinary))
    assert all(x % 3 == 0 for x in unit)
    target = [5 * (x // 3) for x in unit]
    assert len({v for edge in holes for v in edge}) == 2 * len(holes)
    assert Counter(v for e in ordinary + holes for v in e) == dict.fromkeys(range(n), 3)
    tree(n, ordinary)
    if exhaustive:
        shores = range(1, (1 << n) - 1)
    else:
        # Three holes give 3j(S)<=9. A failure has ordinary width <=4,
        # since every ordinary crossing costs at least two. Include both shores.
        assert len(holes) == 3
        full = (1 << n) - 1
        shores = [s for t, _ in small_cuts(n, ordinary, 4) for s in (t, full ^ t)]
    inequalities = []
    for s in shores:
        h = [((s >> a) & 1) - ((s >> b) & 1) for a, b in ordinary]
        rhs = 2 * h.count(1) + 7 * h.count(-1)
        if rhs < 3 * len(holes):
            row = tuple(((s >> a) & 1) - ((s >> b) & 1) for a, b in holes)
            inequalities.append((row, rhs))
    result = {}
    for signs in product((-1, 1), repeat=len(holes)):
        by_cut = all(3 * sum(a * b for a, b in zip(row, signs)) <= rhs
                     for row, rhs in inequalities)
        assert by_cut == integral_test(n, ordinary, holes, signs, target, unit)
        if exhaustive:
            assert by_cut == cotree_test(n, ordinary, holes, signs, target)
        result[signs] = by_cut
    return result


def has_cycle(n, edges, shore):
    parent = list(range(n))

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for a, b in edges:
        if shore & (1 << a) and shore & (1 << b):
            x, y = root(a), root(b)
            if x == y:
                return True
            parent[x] = y
    return False


def two_banks(order, offsets, subdivisions):
    """Delete point 0 from each bank. Use opposite bipartitions in the two copies."""
    retained = [v for v in range(2 * order) if v != 0]
    side = {v: i for i, v in enumerate(retained)}
    width = len(side) + len(subdivisions)
    ordinary = []
    ports = []
    for line in range(order):
        for shift in offsets:
            point = (line + shift) % order
            if point == 0:
                ports.append(side[order + line])
                continue
            a, b = side[order + line], side[point]
            if (line, point) in subdivisions:
                mid = len(side) + subdivisions.index((line, point))
                ordinary.extend([(a, mid), (mid, b)])
            else:
                ordinary.append((a, b))
    assert len(ports) == 3
    ordinary += [(b + width, a + width) for a, b in ordinary]
    # The three native seam arcs leave sources on the left bank.
    ordinary.extend((a, a + width) for a in ports)
    holes = [(a, a + width) for a in range(len(side), width)]
    return 2 * width, ordinary, holes


def check_signed_fano():
    """Compare signed determinant cancellation with literal not-all-equal assignments."""
    n = 7
    lines = [(i, (i + 1) % n, (i + 3) % n) for i in range(n)]
    terms = []
    for perm in permutations(range(n)):
        if all(j in lines[i] for i, j in enumerate(perm)):
            inversions = sum(a > b for a, b in combinations(perm, 2))
            terms.append((list(enumerate(perm)), (-1) ** inversions))
    permanent = len(terms)
    assert permanent == 24

    # The seven diagonal incidences and the first six +1 incidences form a
    # spanning tree. Row/column sign switches make them positive, preserving
    # absolute determinant and permuting the set of satisfying assignments.
    free = [(i, (i + 3) % n) for i in range(n)] + [(6, 0)]
    profiles = {}
    for bits in product((False, True), repeat=len(free)):
        negative = frozenset(e for e, b in zip(free, bits) if b)
        determinant = sum(sgn * (-1) ** sum(e in negative for e in matching)
                          for matching, sgn in terms)
        signs = [[-1 if (i, j) in negative else 1 for j in line]
                 for i, line in enumerate(lines)]
        count = 0
        for assignment in product((-1, 1), repeat=n):
            if all(abs(sum(s * assignment[j] for j, s in zip(line, row))) == 1
                   for line, row in zip(lines, signs)):
                count += 1
        assert (count > 0) == (abs(determinant) < permanent)
        profiles[negative] = (determinant, count)
    assert profiles[frozenset()] == (24, 0)
    assert profiles[frozenset({(0, 3)})] == (8, 10)
    solvable = sum(count > 0 for _, count in profiles.values())
    assert solvable == 255
    print(f"Signed Fano: {solvable}/{len(profiles)} switching classes solvable; "
          "permanent 24, determinants 24 and 8, literal assignments 0 and 10 for positive and one-flip fixtures")


def check_fano_shores():
    """Test all physical endpoint positions for each subfamily of the seven lines."""
    lines = [sum(1 << ((i + offset) % 7) for offset in (0, 1, 3)) for i in range(7)]
    # Tails occupy the low seven bits, heads the high seven. Each unsplit
    # pair lies wholly inside or wholly outside; only tails lie inside on a line.
    options = [[(inside << 7) | inside | line for inside in range(128) if not inside & line]
               for line in lines]
    assert all(len(rows) == 16 for rows in options)

    def split_set(shore):
        return (shore ^ (shore >> 7)) & 127

    compatible = {}
    for i, j in combinations(range(7), 2):
        compatible[i, j] = {(x, y) for x in options[i] for y in options[j]
                            if split_set(x & y) in lines and split_set(x | y) in lines}
    assert all(len(pairs) == 32 for pairs in compatible.values())
    counts = [0] * 8

    def extend(chosen, start):
        counts[len(chosen)] += 1
        for j in range(start, 7):
            for y in options[j]:
                if all((x, y) in compatible[i, j] for i, x in chosen):
                    extend(chosen + [(j, y)], j + 1)

    extend([], 0)
    assert counts == [1, 112, 672, 56, 0, 0, 0, 0]
    print(f"Physical Fano shores: compatible families by size 0 through 7: {counts}")


def check_overlapping_triples():
    """Test all four antipodal clauses on the four holes e,f,a,b."""
    triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    words = [(1, x, y) for x, y in product((-1, 1), repeat=2)]
    assignments = set(product((-1, 1), repeat=4))
    blocked = {(sites, w): {x for x in assignments if tuple(x[i] for i in sites) == w}
               for sites in triples for w in product((-1, 1), repeat=3)}
    abstract, physical = Counter(), Counter()
    singletons = 0
    for clauses in product(words, repeat=4):
        forbidden = [blocked[sites, w] | blocked[sites, tuple(-v for v in w)]
                     for sites, w in zip(triples, clauses)]
        count = len(assignments.difference(*forbidden))
        abstract[count] += 1
        left, right, new, last = clauses
        # Normalization aligns e. The first two rows oppose on f, and the
        # three-hole extreme inherits the outward tails of a and b.
        if left[1] == -right[1] and new == (1, left[2], right[2]):
            assert forbidden[0] & forbidden[2] and forbidden[1] & forbidden[2]
            physical[count] += 1
            for w in (last, tuple(-v for v in last)):
                assert assignments.difference(*forbidden[:3], blocked[triples[3], w])
                singletons += 1
    assert abstract == {0: 8, 4: 120, 6: 104, 8: 24}
    assert physical == {4: 8, 6: 16, 8: 8} and singletons == 64
    print(f"Four overlapping triples: all {sum(physical.values())} forced signings "
          f"have at least four assignments, all {singletons} singleton variants pass; "
          f"{abstract[0]} of {sum(abstract.values())} unrestricted signings fail")


def main():
    fixtures = [
        ("K4", (4, [(v, (v + 1) % 4) for v in range(4)], [(0, 2), (1, 3)])),
        ("K3,3", (6, [(v, (v + 1) % 6) for v in range(6)], [(v, v + 3) for v in range(3)])),
        ("two punctured K3,3 banks", two_banks(3, (0, 1, 2), [(0, 1), (1, 2), (2, 1)])),
    ]
    for name, data in fixtures:
        profile = sign_tests(*data, exhaustive=True)
        if name.startswith("two"):
            assert not profile[1, 1, 1]
        print(f"{name}: {sum(profile.values())}/{len(profile)} signs restored, by all shores, cotree currents, and integral flow")

    n, ordinary, holes = two_banks(7, (0, 1, 3), [(1, 1), (2, 2), (3, 3)])
    edges = ordinary + holes
    assert n == 32 and len(set(tuple(sorted(e)) for e in edges)) == len(edges) == 48
    full = (1 << n) - 1
    histogram = Counter()
    for shore, boundary in small_cuts(n, edges, 5):
        histogram[boundary.bit_count()] += 1
        assert not (has_cycle(n, edges, shore) and has_cycle(n, edges, full ^ shore))
    bank = (1 << (n // 2)) - 1
    ordinary_crossings = [((bank >> a) & 1) - ((bank >> b) & 1) for a, b in ordinary]
    assert ordinary_crossings.count(1) == 3 and ordinary_crossings.count(-1) == 0
    assert all(bank & (1 << a) and not bank & (1 << b) for a, b in holes)
    assert has_cycle(n, edges, bank) and has_cycle(n, edges, full ^ bank)
    profile = sign_tests(n, ordinary, holes, exhaustive=False)
    failures = [s for s, ok in profile.items() if not ok]
    assert failures == [(1, 1, 1)]
    patterns = sum(comb(n - 1, r) for r in range(1, 6))
    print(f"Heawood banks: {patterns} tree cut patterns, physical cuts through five {dict(sorted(histogram.items()))}, cyclic connectivity exactly 6")
    print(f"Heawood banks: {sum(profile.values())}/{len(profile)} signs restored; forbidden {failures}")

    check_signed_fano()
    check_fano_shores()
    check_overlapping_triples()


if __name__ == "__main__":
    main()

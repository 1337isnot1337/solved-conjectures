"""Compare the affine Klein-group count with directly enumerated four-sheet flows."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial, prod

from verify_four_compatible_sections import compatible_tuples, physical_rows, ring_centers


def determinant(x, y):
    return ((x & 1) * (y >> 1)) ^ ((x >> 1) * (y & 1))


def binary_count(equations, variables):
    """Each row is a bit mask for the variables plus one right-hand-side bit."""
    pivots = {}
    variable_mask = (1 << variables) - 1
    for row in equations:
        while row & variable_mask:
            pivot = (row & variable_mask).bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
        else:
            if row:
                return 0
    return 1 << (variables - len(pivots))


def two_sat(variables, clauses):
    """Literal 2*v+s means that variable v takes value s."""
    graph = [[] for _ in range(2*variables)]
    transpose = [[] for _ in graph]
    for a, b in clauses:
        for x, y in ((a ^ 1, b), (b ^ 1, a)):
            graph[x].append(y)
            transpose[y].append(x)
    seen = set()
    order = []

    def post(x):
        seen.add(x)
        for y in graph[x]:
            if y not in seen:
                post(y)
        order.append(x)

    for x in range(len(graph)):
        if x not in seen:
            post(x)
    component = {}
    for x in reversed(order):
        if x in component:
            continue
        stack = [x]
        component[x] = x
        while stack:
            y = stack.pop()
            for z in transpose[y]:
                if z not in component:
                    component[z] = x
                    stack.append(z)
    return all(component[x] != component[x ^ 1] for x in range(0, len(graph), 2))


def omission_sat(nc, strands, pins, circuit, offsets):
    """One complementary coordinate relation per strand; one binary choice per dirty ring."""
    directions = [set() for _ in range(nc)]
    for a, b, d, _ in strands:
        directions[a].add(d)
        directions[b].add(d)
    for ds in directions:
        for d in (1, 2, 3):
            if len(ds) < 2:
                ds.add(d)
    coord = {(c, d): j for j, (c, d) in enumerate(
        (c, d) for c, ds in enumerate(directions) for d in sorted(ds))}
    branch = [sorted(coord[c, d] for d in ds) for c, ds in enumerate(directions) if len(ds) == 3]
    clauses = []

    def xor_clauses(a, b, target):
        return [(2*a+1, 2*b+target), (2*a, 2*b+(target ^ 1))]

    for a, b, d, rhs in strands:
        clauses.extend(xor_clauses(coord[a, d], coord[b, d], rhs))
    for ring, alternatives in enumerate(pins):
        selector = len(coord) + ring
        for bit, required in enumerate(alternatives):
            for e in required:
                c = circuit[e]
                for d in sorted(directions[c])[:2]:
                    needed = determinant(d, offsets[e])  # Named sheet is color zero.
                    clauses.append((2*selector + (bit ^ 1), 2*coord[c, d]+needed))
    for fixed in product((0, 1), repeat=len(branch)):
        trial = clauses.copy()
        for (a, b, c), bit in zip(branch, fixed):
            trial.append((2*a+bit, 2*a+bit))
            trial.extend(xor_clauses(b, c, bit))
        if two_sat(len(coord)+len(pins), trial):
            return True, len(branch)
    return False, len(branch)


def klein_count(edges, sizes, counts, *, pins=None, decisions=None):
    # Use literal halfedge indices so loops have two distinct incidences.
    sockets = defaultdict(list)
    outward = []
    for i, ((u, v), x) in enumerate(zip(edges, sizes)):
        sockets[u].append(2*i)
        sockets[v].append(2*i+1)
        outward.extend((x, 4-x))

    balanced_pairs = {}
    junctions = {}
    odd_pairs = []
    for half in sockets.values():
        assert len(half) == 3 and sum(outward[h] for h in half) % 4 == 0
        odd = [h for h in half if outward[h] & 1]
        balanced = [h for h in half if outward[h] == 2]
        assert len(odd) in (0, 2)
        if len(balanced) == 2:
            a, b = balanced
            balanced_pairs[a], balanced_pairs[b] = b, a
        if odd:
            a, b = odd
            junction = None
            if balanced:
                junction, = balanced
                assert outward[a] == outward[b]
                # The outward size-two socket uses the opposite affine line for (1,1,2).
                junctions[junction] = (a//2, outward[a] == 1)
            odd_pairs.append((a//2, b//2, junction))

    used = set()
    strands = []
    for start in junctions:
        if start//2 in used:
            continue
        h = start
        while True:
            used.add(h//2)
            h ^= 1
            if h in junctions:
                strands.append((start, h))
                break
            h = balanced_pairs[h]
    even_circles = 0
    for i, x in enumerate(sizes):
        if x != 2 or i in used:
            continue
        even_circles += 1
        h = 2*i
        while h//2 not in used:
            used.add(h//2)
            h = balanced_pairs[h ^ 1]

    odd_edges = [i for i, x in enumerate(sizes) if x & 1]
    result = 0
    for differences in product((1, 2, 3), repeat=len(strands)):
        counts['difference choices'] += 1
        at = {h: d for ends, d in zip(strands, differences) for h in ends}
        adjacent = defaultdict(list)
        for a, b, h in odd_pairs:
            d = at[h] if h is not None else 0
            adjacent[a].append((b, d))
            adjacent[b].append((a, d))
        colors = {}
        circuit = {}
        closed = True
        nc = 0
        for e in odd_edges:
            if e in colors:
                continue
            colors[e], circuit[e] = 0, nc
            stack = [e]
            while stack:
                a = stack.pop()
                for b, d in adjacent[a]:
                    candidate = colors[a] ^ d
                    if b not in colors:
                        colors[b], circuit[b] = candidate, nc
                        stack.append(b)
                    elif colors[b] != candidate:
                        closed = False
            nc += 1
        if not closed:
            continue
        counts['closed differences'] += 1
        equations = []
        links = []
        for ends, d in zip(strands, differences):
            mask = 0
            rhs = 1  # The two outward balanced subsets are complements.
            for h in ends:
                e, complement = junctions[h]
                rhs ^= determinant(d, colors[e]) ^ complement
                for bit in (0, 1):
                    mask ^= determinant(d, 1 << bit) << (2*circuit[e]+bit)
            equations.append((rhs << (2*nc)) | mask)
            a, b = (circuit[junctions[h][0]] for h in ends)
            links.append((a, b, d, rhs))
        offsets = binary_count(equations, 2*nc)
        if not offsets:
            counts['closed but inconsistent'] += 1
        if pins is not None:
            key = tuple((ends[0]//2, d) for ends, d in zip(strands, differences))
            exists, branches = omission_sat(nc, links, pins, circuit, colors)
            decisions[key] = exists
            counts['systems with ternary-coordinate branch'] += branches > 0
            if exists:
                assert offsets
        result += offsets * 6**even_circles
    return result


def direct_count(edges, sizes):
    """Enumerate individual binary circulations and match their integer edge totals."""
    n = 1 + max(v for e in edges for v in e)
    target = [0]*n
    for (a, b), x in zip(edges, sizes):
        target[a] += x
        target[b] -= x
    assert all(d % 4 == 0 for d in target)
    rows = []
    for row in product((0, 1), repeat=len(edges)):
        div = [0]*n
        for (a, b), x in zip(edges, row):
            div[a] += x
            div[b] -= x
        if all(4*x == y for x, y in zip(div, target)):
            rows.append(row)
    return ordered_count(rows, sizes)


def ordered_count(rows, totals):
    return sum(24 // prod(factorial(m) for m in Counter(ids).values())
               for ids in compatible_tuples(rows, totals))


def physical_repairs(pool, totals, centers, g, marked, k, kernel):
    """Enumerate orders of the four physical sheets, using the literal fused currents on sheet 0."""
    tests = set()
    sample = next(iter(kernel))
    keys = [e for e, _ in sample]
    upper = {e: (centers[e]+1 if e < 2*k else
                 2*g[e] if e-2*k in marked else 1) for e in keys}
    successful = total = 0
    ring_profiles = set()
    for ids in compatible_tuples(pool, totals):
        for ordered in set(permutations(ids)):
            physical = [pool[i] for i in ordered]
            key = []
            for e in keys:
                a, b = [i for i, row in enumerate(physical) if row[e] == upper[e]]
                key.append((e, a ^ b))
            key = tuple(key)
            assert key in kernel
            total += 1
            sheet = physical[0]
            profile = []
            for ring in range(2):
                values = {(sheet[e] + 2*g[e]) % 5 for e in range(ring*k, (ring+1)*k)}
                # Zero is absent on clean circuits; on a dirty circuit choose an absent 2 or 3.
                profile.append(not {0, 2, 3} <= values)
            ring_profiles.add(tuple(profile))
            if all(profile):
                tests.add(key)
                successful += 1
    assert tests == {key for key, ok in kernel.items() if ok}
    return total, successful, ring_profiles


def prisms(k, counts):
    rings = [(j*k + v, j*k + (v+1) % k) for j in range(2) for v in range(k)]
    spokes = [(v, k+v) for v in range(k)]
    even_rows = physical_rows([(-1, 0, 1)]*k, (-1, 0, 1))
    sectors = labelings = 0
    for bits in range(1 << k):
        marked = {v for v in range(k) if (bits >> v) & 1}
        if (k-len(marked)) % 2:
            continue
        allowed = [(-2, 0, 2) if v in marked else (-1, 1) for v in range(k)]
        phase_rows = defaultdict(list)
        for row in physical_rows(allowed, (1, 2, 3, 4)):
            phase_rows[tuple(2 if x & 1 else 3 for x in row[:2*k])].append(row)
        for g in even_rows:
            if any(not g[2*k+v] for v in marked):
                continue
            oriented = rings + [(b, a) if v in marked and g[2*k+v] < 0 else (a, b)
                                for v, (a, b) in enumerate(spokes)]
            for first, second in product((2, 3), repeat=2):
                centers = ring_centers(k, marked, first) + ring_centers(k, marked, second)
                sizes = [7-2*c+z for c, z in zip(centers, g[:2*k])]
                sizes += [1 if v in marked else 2+g[2*k+v] for v in range(k)]
                assert {e for e, x in enumerate(sizes) if x & 1} == (
                    set(range(2*k)) ^ {e for e, z in enumerate(g) if z})
                pool = [row for row in phase_rows[centers]
                        if all(row[2*k+v] in (0, 2*g[2*k+v]) for v in marked)]
                totals = tuple((10 if e < 2*k else 0)+2*z for e, z in enumerate(g))
                pins = []
                for ring in range(2):
                    edges = range(ring*k, (ring+1)*k)
                    if any(g[e] and g[e] != 2*centers[e]-5 for e in edges):
                        pins.append(tuple([e for e in edges if not g[e] and centers[e] == c]
                                          for c in (3, 2)))
                decisions = {}
                predicted = klein_count(oriented, sizes, counts, pins=pins, decisions=decisions)
                actual, good, profiles = physical_repairs(pool, totals, centers, g, marked, k, decisions)
                if not good:
                    assert k == 4 and profiles == {(True, False), (False, True)}
                    counts['separate but not simultaneous repairs'] += 1
                    if (not marked and centers == (2, 3)*4
                            and g == (0, 0, -1, -1, 0, 0, 1, 1, -1, 0, 1, 0)):
                        assert actual == 24
                        counts['specified coupled obstruction'] += 1
                counts['dirty aggregates'] += bool(pins)
                counts['successful aggregates'] += bool(good)
                counts['successful labeled repairs'] += good
                counts['successful fixed difference choices'] += sum(decisions.values())
                assert actual == predicted and actual, (k, marked, g, centers, actual, predicted)
                sectors += 1
                labelings += actual
    return sectors, labelings


def small_fixtures(counts):
    graphs = [
        [(0, 1)]*3,
        [(0, 0), (1, 1), (0, 1)],
        list(combinations(range(4), 2)),
    ]
    sectors = labelings = 0
    for edges in graphs:
        for sizes in product(range(5), repeat=len(edges)):
            demand = Counter()
            for (u, v), x in zip(edges, sizes):
                demand[u] += x
                demand[v] -= x
            if any(x % 4 for x in demand.values()):
                continue
            actual = direct_count(edges, sizes)
            assert klein_count(edges, sizes, counts) == actual
            sectors += 1
            labelings += actual
    return sectors, labelings


def closed_obstruction():
    """All nine difference choices close. Only the six unequal pairs extend."""
    edges = list(combinations(range(4), 2))
    sizes = (1, 1, 2, 2, 3, 3)
    options = [[m for m in range(16) if m.bit_count() == x] for x in sizes]
    demand = (1, 2, 2, 1)  # Number of outward memberships on each individual sheet.
    by_differences = Counter()
    for assign in product(*options):
        rows = [[] for _ in demand]
        for (a, b), mask in zip(edges, assign):
            rows[a].append(mask)
            rows[b].append(15 ^ mask)
        if any(sum(m >> bit & 1 for m in row) != needed
               for row, needed in zip(rows, demand) for bit in range(4)):
            continue
        differences = []
        for e in (2, 3):
            a, b = (j for j in range(4) if assign[e] >> j & 1)
            differences.append(a ^ b)
        by_differences[tuple(differences)] += 1
    assert by_differences == {(d, h): 4 for d in (1, 2, 3) for h in (1, 2, 3) if d != h}
    counts = Counter()
    assert klein_count(edges, sizes, counts) == 24
    assert counts == {'difference choices': 9, 'closed differences': 9, 'closed but inconsistent': 3}


def main():
    counts = Counter()
    instances = [prisms(k, counts) for k in (3, 4)]
    assert sum(x for x, _ in instances) == 996
    assert sum(y for _, y in instances) == 29920
    assert counts['difference choices'] == 13428 and counts['closed differences'] == 10116
    assert counts['closed but inconsistent'] == 3564
    assert counts['systems with ternary-coordinate branch'] == 1512
    assert counts['dirty aggregates'] == 924 and counts['successful aggregates'] == 932
    assert counts['successful labeled repairs'] == 21832
    assert counts['successful fixed difference choices'] == 6264
    assert counts['separate but not simultaneous repairs'] == 64
    assert counts['specified coupled obstruction'] == 1
    print(f'Prisms (aggregates, labeled decompositions): {instances}; {dict(counts)}')
    extra = Counter()
    extra_totals = small_fixtures(extra)
    assert extra_totals == (356, 2364)
    closed_obstruction()
    print(f'Loop/parallel/K4 exhaustive fixtures: {extra_totals}; {dict(extra)}')
    print('K4 fixed aggregate: 9 closed pairs, 3 inconsistent, 6 unequal pairs with 4 offsets each')


if __name__ == '__main__':
    main()

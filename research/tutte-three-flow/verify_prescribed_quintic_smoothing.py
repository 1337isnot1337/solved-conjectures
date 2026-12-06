"""Check native edge splits, cographic rank and mandatory-incidence lifts."""

from itertools import combinations, product

from verify_fifteen_cell_colouring_parity import extend, ordinary_profiles, reduce_column, star_lists


def geometry(edges, arms, partners):
    """Trace actual wires through degree-two copies, including closed components."""
    n = len(arms)
    copies = {v: n + i for i, v in enumerate(partners)}
    incident = [[] for _ in range(n + len(copies))]
    for e, pair in enumerate(edges):
        a, b = [copies[v] if v in partners and e in (arms[v], partners[v]) else v for v in pair]
        incident[a].append((e, b))
        incident[b].append((e, a))

    visited, traced = set(), [[] for _ in arms]
    for v in range(n):
        for edge, end in incident[v]:
            if edge in visited:
                continue
            visited.add(edge)
            while end >= n:
                (a, x), (b, y) = incident[end]
                edge, end = (a, x) if b == edge else (b, y)
                assert edge not in visited
                visited.add(edge)
            traced[v].append(end)
            traced[end].append(v)
    detached = 0
    for v in copies.values():
        for edge, end in incident[v]:
            if edge in visited:
                continue
            detached += 1
            while edge not in visited:
                visited.add(edge)
                (a, x), (b, y) = incident[end]
                edge, end = (a, x) if b == edge else (b, y)
    assert len(visited) == len(edges)

    parts, color, bipartite = 0, {}, True
    for v in range(n):
        if v not in color:
            parts += 1
            color[v] = 0
            queue = [v]
            for a in queue:
                for b in traced[a]:
                    if b not in color:
                        queue.append(b)
                        color[b] = 1 - color[a]
                    elif color[b] == color[a]:
                        bipartite = False
    return parts, detached, bipartite


def cographic_columns(stars, count):
    cut_basis = {}
    for star in stars:
        larger = extend(cut_basis, sum(1 << i for i in star))
        if larger is not None:
            cut_basis = larger
    return [reduce_column(1 << i, cut_basis) for i in range(count)]


def construct(columns, stars, arms, profile):
    # Remove a witnessed zero sum, preserving feasibility of the minority.
    planted = list(profile)
    while True:
        pivots = {}
        toggled = {}
        for v, (a, m) in enumerate(zip(arms, planted)):
            if a == m:
                continue
            x, support = columns[a] ^ columns[m], 1 << v
            while x and x.bit_length() in pivots:
                old_x, old_support = pivots[x.bit_length()]
                x ^= old_x
                support ^= old_support
            if not x:
                for w in range(len(stars)):
                    if support >> w & 1:
                        planted[w] = arms[w]
                break
            pivots[x.bit_length()] = (x, support)
            toggled[v] = m
        else:
            break
    basis = {high - 1: x for high, (x, _) in pivots.items()}
    for v in range(len(stars)):
        if v in toggled:
            continue
        for t in stars[v]:
            larger = extend(basis, columns[t] ^ columns[arms[v]])
            if larger is not None:
                toggled[v], basis = t, larger
                break
        else:
            raise AssertionError('No independent conserving partner')
    return toggled, tuple(planted)


def fixture(n, edges, initial):
    stars = star_lists(edges, n)
    cols = cographic_columns(stars, len(edges))
    profiles = set(ordinary_profiles(edges, stars))
    supplied = min(profiles)
    arm_count = corrections = 0
    for arms in product(*stars):
        partners, final = construct(cols, stars, arms, supplied)
        assert final in profiles and all(final[v] in (arms[v], partners[v]) for v in range(n))
        assert geometry(edges, arms, partners) == (1, 0, True)
        arm_count += 1
        corrections += final != supplied

    initial = [edges.index(tuple(sorted(e))) for e in initial]
    alts = [[e for e in star if e != a] for a, star in zip(initial, stars)]
    boxes = 0
    for row in product(*alts):
        basis, partners = {}, {}
        for v, t in enumerate(row):
            partners[v] = t
            bigger = extend(basis, cols[t] ^ cols[initial[v]])
            if bigger is not None:
                basis = bigger
            parts, circles, bipartite = geometry(edges, initial, partners)
            assert len(basis) == len(partners) + 1 - parts - circles
        observed = sum(all(m[v] in (initial[v], row[v]) for v in range(n)) for m in profiles)
        assert observed == (2**(parts + circles - 1) if bipartite else 0)
        boxes += 1
    return arm_count, corrections, boxes


if __name__ == '__main__':
    dipole = [(0, 1)] * 5
    k4 = list(combinations(range(4), 2)) + [(0, 1), (1, 2), (2, 3), (0, 3)]
    k6 = list(combinations(range(6), 2))
    hamilton = [(i, (i + 1) % 6) for i in range(6)]
    for n, edges, base in ((2, dipole, [(0, 1)] * 2), (4, k4, [(0, 1), (1, 2), (2, 3), (0, 3)]),
                           (6, k6, hamilton)):
        print(n, 'sites: prescribed bases, changed profiles, full boxes:', fixture(n, edges, base))

    mandatory = [k6.index(tuple(sorted(e))) for e in hamilton]
    incoming = {v: mandatory[(v - 1) % 6] for v in range(6)}
    assert geometry(k6, mandatory, incoming) == (1, 1, False)
    for last, expected in (((1, 5), False), ((3, 5), True)):
        alternates = [(0, 2), (0, 1), (0, 2), (0, 3), (0, 4), last]
        pairs = {v: k6.index(e) for v, e in enumerate(alternates)}
        assert geometry(k6, mandatory, pairs) == (1, 0, expected)

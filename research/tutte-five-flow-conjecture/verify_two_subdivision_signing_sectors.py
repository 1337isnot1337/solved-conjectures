"""Enumerate native F5 flows and check all signing sectors for double subdivision."""

from collections import Counter, defaultdict
from itertools import combinations

from verify_two_site_dipole_correlations import flows


ODD = (0, 1, -3, 3, -1)


def signing(stars):
    divergences = [sum(ODD[current] for current in star) for star in stars]
    assert all(abs(value) == 5 for value in divergences)
    return sum(1 << site for site, value in enumerate(divergences) if value == 5)


def insert(n, edges, first, second):
    result = []
    for i, (u, v) in enumerate(edges):
        if i in (first, second):
            middle = n + (i == second)
            result.extend(((u, middle), (middle, v)))
        else:
            result.append((u, v))
    return result + [(n, n + 1)]


def four_paths(n, edges, values, first, second, start, end):
    capacity = [[0] * n for _ in range(n)]
    for i, ((u, v), value) in enumerate(zip(edges, values)):
        outward = ODD[value]
        capacity[u][v] += (3 + outward) // 2
        capacity[v][u] += (3 - outward) // 2
        if i in (first, second):
            tail, head = (u, v) if outward == 3 else (v, u)
            capacity[tail][head] -= 1
    for _ in range(4):
        parent = {start: None}
        queue = [start]
        for u in queue:
            for v, copies in enumerate(capacity[u]):
                if copies and v not in parent:
                    parent[v] = u
                    queue.append(v)
            if end in parent:
                break
        if end not in parent:
            return False
        v = end
        while v != start:
            u = parent[v]
            capacity[u][v] -= 1
            capacity[v][u] += 1
            v = u
    return True


def check_graph(n, edges):
    all_sites = (1 << n) - 1
    masks = [(1 << u) | (1 << v) for u, v in edges]
    widths = [sum((mask & shore).bit_count() == 1 for mask in masks)
              for shore in range(1 << n)]
    native = list(flows(n, edges, [0] * n))
    native_signs = {signing(stars) for _, stars in native}
    tables = defaultdict(Counter)
    pairs = [(i, j) for i in range(len(edges)) for j in range(len(edges)) if i != j]
    # Reversing every augmented current gives the reverse-ordered table.
    for i, j in combinations(range(len(edges)), 2):
        graph = insert(n, edges, i, j)
        for values, stars in flows(n + 2, graph, [0] * (n + 2)):
            if values[-1] != 3:
                continue
            signs = signing(stars)
            assert signs >> n == 1
            old = signs & all_sites
            tables[old][i, j] += 1
            tables[all_sites ^ old][j, i] += 1

    rectangles = 0
    nontrivial_minors = 0
    for positive in combinations(range(n), n // 2):
        sign = sum(1 << site for site in positive)
        p = [(3 * width - 5 * (2 * (sign & s).bit_count() - s.bit_count())) // 2
             for s, width in enumerate(widths)]
        minimum = min(p)
        assert (minimum == 0) == (sign in native_signs)
        minimizers = [s for s, val in enumerate(p) if val == minimum]
        intersection, union = all_sites, 0
        for s in minimizers:
            intersection &= s
            union |= s
        table = tables[sign]
        if minimum == -1:
            rectangles += 1
            firsts = [i for i, mask in enumerate(masks) if not mask & union]
            seconds = [j for j, mask in enumerate(masks) if mask & intersection == mask]
            assert len(firsts) >= 3 and len(seconds) >= 3
            for edge in masks:
                if (edge & intersection).bit_count() == 1:
                    assert edge & intersection & sign
                if (edge & union).bit_count() == 1:
                    assert edge & ~union & ~sign
            assert set(table) == {(i, j) for i in firsts for j in seconds}
            for i, i2 in combinations(firsts, 2):
                for j, j2 in combinations(seconds, 2):
                    assert table[i, j] * table[i2, j2] == table[i, j2] * table[i2, j]
                    nontrivial_minors += 1
        elif minimum < -1:
            assert not table
        # Only the shore slacks -1 and 0 can obstruct the general criterion.
        negative = [s for s, value in enumerate(p) if value < 0]
        zeros = [s for s, value in enumerate(p) if value == 0]
        for i, j in pairs:
            a, b = masks[i], masks[j]
            expected = (minimum >= -1 and
                        all(not a & s and b & s == b for s in negative) and
                        all(not a & s or b & s == b for s in zeros))
            assert expected == bool(table[i, j])

    counts = Counter()
    for values, stars in native:
        old = signing(stars)
        for i, j in pairs:
            if masks[i] & masks[j] or abs(ODD[values[i]]) != 3 or abs(ODD[values[j]]) != 3:
                continue
            a = edges[i][ODD[values[i]] < 0]
            b = edges[j][ODD[values[j]] > 0]
            assert old & (1 << a) and not old & (1 << b)
            updated = old ^ (1 << a) ^ (1 << b)
            actual = four_paths(n, edges, values, i, j, a, b)
            assert actual == bool(tables[updated][i, j])
            counts['diagonals'] += 1
            if actual:
                counts['repairs'] += 1
                if not tables[old][i, j] and not tables[old][j, i]:
                    counts['new'] += 1
                if updated not in native_signs:
                    counts['deficient'] += 1
    return len(native), rectangles, nontrivial_minors, counts


def prism(m):
    cycle = [(i, (i + 1) % m) for i in range(m)]
    return cycle + [(i + m, j + m) for i, j in cycle] + [(i, i + m) for i in range(m)]


if __name__ == "__main__":
    graphs = [('K4', 4, list(combinations(range(4), 2))),
              ('triangular prism', 6, prism(3)), ('cube', 8, prism(4))]
    petersen = ([(i, (i + 1) % 5) for i in range(5)]
                + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
                + [(i, i + 5) for i in range(5)])
    graphs.append(('Petersen', 10, petersen))
    total = Counter()
    for name, n, edges in graphs:
        rows, rectangles, minors, counts = check_graph(n, edges)
        total.update(counts)
        print(f'{name}: {rows} native rows, {rectangles} rectangles, {minors} minors, '
              f'{dict(counts)}')
    assert total == {'diagonals': 13512, 'repairs': 9456, 'new': 3504, 'deficient': 5496}

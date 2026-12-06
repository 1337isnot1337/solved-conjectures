"""Compare signed-cover reachability with exact physical cut intervals."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def two_defect_rows(n, edges, e, f, value):
    ordinary = [i for i in range(len(edges)) if i not in (e, f)]
    adjacency = [[] for _ in range(n)]
    for i in ordinary:
        u, v = edges[i]
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))
    order, parent = [0], {0: None}
    for u in order:
        for v, i in adjacency[u]:
            if v not in parent:
                parent[v] = (u, i)
                order.append(v)
    assert len(order) == n
    tree = {parent[v][1] for v in order[1:]}
    chords = [i for i in ordinary if i not in tree]
    for choices in product(range(1, 5), repeat=len(chords)):
        row = [0]*len(edges)
        row[e] = row[f] = value
        div = [0]*n
        for v in edges[e]:
            div[v] += value
        for v in edges[f]:
            div[v] -= value
        for i, x in zip(chords, choices, strict=True):
            u, v = edges[i]
            row[i] = x
            div[u] += x
            div[v] -= x
        for v in reversed(order[1:]):
            u, i = parent[v]
            sign = 1 if edges[i][0] == v else -1
            row[i] = (-sign*div[v]) % 5
            if row[i] == 0:
                break
            div[v] += sign*row[i]
            div[u] -= sign*row[i]
        else:
            assert all(d % 5 == 0 for d in div)
            yield row, div


def ordinary_cut_interval(n, edges, e, f, div):
    lower, upper = Fraction(1), Fraction(4)
    for mask in range(1, (1 << n)-1):
        inside = [(mask >> v) & 1 for v in range(n)]
        total = sum(inside[v]*div[v] for v in range(n))
        slope = sum(inside[v] for v in edges[e]) - sum(inside[v] for v in edges[f])
        outward = inward = 0
        for i, (u, v) in enumerate(edges):
            if i not in (e, f):
                outward += inside[u]*(1-inside[v])
                inward += inside[v]*(1-inside[u])
        intercept = total - (4*outward-inward)
        if slope > 0:
            lower = max(lower, Fraction(intercept, slope))
        elif slope < 0:
            upper = min(upper, Fraction(intercept, slope))
        else:
            assert intercept <= 0
    assert lower <= upper
    return lower, upper


def cover_motion(n, edges, signs, focus, row, direction):
    arcs = [[] for _ in range(2*n)]
    source = target = None
    for i, ((u, v), (first, second)) in enumerate(zip(edges, signs, strict=True)):
        for step in (-1, 1):
            if not 1 <= row[i]+step <= 4 or (i == focus and step != direction):
                continue
            a, b = 2*u + (first*step < 0), 2*v + (second*step > 0)
            arcs[a].append(b)
            arcs[b ^ 1].append(a ^ 1)
            if i == focus:
                source, target = b, a
    reached = {source}
    queue = [source]
    for u in queue:
        for v in arcs[u]:
            if v not in reached:
                reached.add(v)
                queue.append(v)
    return target in reached


def audit(name, n, edges, e, f):
    states = Counter()
    signs = [(1, -1)]*len(edges)
    signs[e], signs[f] = (1, 1), (-1, -1)
    for value, step in ((2, 1), (3, -1)):
        for row, div in two_defect_rows(n, edges, e, f, value):
            lower, upper = ordinary_cut_interval(n, edges, e, f, div)
            assert all(x.denominator <= 2 for x in (lower, upper))
            physical = lower <= Fraction(5, 2) <= upper
            assert physical == cover_motion(n, edges, signs, e, row, step)
            states['open' if physical else 'locked'] += 1
    assert sum(states.values()) > 0
    print(f"{name}: {states['open']} open, {states['locked']} locked.")
    return states


def audit_half_grid(edges, twists):
    """Check each chosen coordinate against all half-integral feasible points."""
    n = max(max(edge) for edge in edges) + 1
    signs = [(1, 1) if i in twists else (1, -1) for i in range(len(edges))]
    hits, integral_rows = set(), []
    for doubled in product(range(2, 9), repeat=len(edges)):
        divergence = [0]*n
        for (u, v), (_, second), x in zip(edges, signs, doubled, strict=True):
            divergence[u] += x
            divergence[v] += second*x
        if any(d % 10 for d in divergence):
            continue
        section = tuple(divergence)
        for i in twists:
            if doubled[i] == 5:
                hits.add((section, i))
        if all(x % 2 == 0 for x in doubled):
            integral_rows.append((section, [x//2 for x in doubled]))

    checked = 0
    for section, row in integral_rows:
        for i in twists:
            if row[i] not in (2, 3):
                continue
            assert cover_motion(n, edges, signs, i, row, 5-2*row[i]) == (
                (section, i) in hits)
            checked += 1
    assert checked
    print(f"K4 with {len(twists)} twists: {checked} half-grid comparisons.")


def audit_cut_intersections():
    # A bridge forbids ordinary restoration while the two signed triangles flow.
    edges = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3)]
    e, f, h = 0, 3, 6
    checked = 0
    for row, _ in two_defect_rows(6, edges, e, f, 1):
        first, second = [], []
        for mask in range(1 << 6):
            inside = [(mask >> v) & 1 for v in range(6)]
            if any(inside[v] for v in edges[e]) or not all(inside[v] for v in edges[f]):
                continue
            boundary = {i: (inside[u]-inside[v])*row[i] % 5
                        for i, (u, v) in enumerate(edges) if inside[u] != inside[v]}
            if all(2*x % 5 == 4 for x in boundary.values()):
                first.append(boundary)
            if sum(4-x for x in boundary.values()) <= 2:
                second.append(boundary)
        assert first and second
        for a, b in product(first, second):
            assert a.keys() & b.keys() == {h}
            assert a[h] == b[h] == 2
            assert len(a) % 5 == len(b) % 5 == 1
            checked += 1
    assert checked
    print(f"Two signed triangles and a bridge: {checked} cut intersections.")


if __name__ == '__main__':
    k4 = list(combinations(range(4), 2))
    k33 = list(product(range(3), range(3, 6)))
    cube = [(u, u ^ d) for u in range(8) for d in (1, 2, 4) if u < u ^ d]
    totals = Counter()
    for name, n, edges, e, f in [
        ('K4', 4, k4, (0, 1), (2, 3)),
        ('K3,3', 6, k33, (0, 3), (1, 4)),
        ('cube', 8, cube, (0, 1), (6, 7)),
    ]:
        totals.update(audit(name, n, edges, edges.index(e), edges.index(f)))
    assert totals['open'] and totals['locked']
    audit_half_grid(k4, {0, 1, 3})
    audit_half_grid(k4, set(range(6)))
    audit_cut_intersections()

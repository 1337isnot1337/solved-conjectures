"""All-root cut parity and an independent enumeration of physical rooted rows."""

from itertools import combinations, product

from verify_two_site_dipole_correlations import flows


def check_danger_table():
    danger = {(d, n, p) for d in range(1, 7) for n in range(3) for p in range(4)
              if d % 2 == n % 2 and 2 * p - 3 * n > d}
    assert danger == {(2, 0, 2), (2, 0, 3), (4, 0, 3), (1, 1, 3)}
    native_widths = set()
    for d, n, p in danger:
        for mate in (0, 1):
            ends = p - mate
            if not 0 <= ends <= 2:
                continue
            matching_cut = mate + (ends == 1)
            if n == 0 and matching_cut % 2 != (d // 2) % 2:
                continue
            width = d + (ends == 1) + min(n + mate, 3 - n - mate)
            native_widths.add((d, n, p, width))
    assert native_widths == {(2, 0, 3, 3), (1, 1, 3, 2)}


def coloring(n, edges):
    used = [set() for _ in range(n)]
    colors = []

    def extend():
        if len(colors) == len(edges):
            return True
        u, v = edges[len(colors)]
        for color in range(3):
            if color in used[u] or color in used[v]:
                continue
            colors.append(color)
            used[u].add(color)
            used[v].add(color)
            if extend():
                return True
            used[u].remove(color)
            used[v].remove(color)
            colors.pop()
        return False

    assert extend()
    return colors


def phases(n, edges, colors, marked, s):
    adjacent = [[] for _ in range(n)]
    for (u, v), color in zip(edges, colors):
        if color != colors[marked]:
            adjacent[u].append(v)
            adjacent[v].append(u)
    part, sign = {}, {}
    blocks = 0
    for first in range(n):
        if first in part:
            continue
        order = [first]
        part[first], sign[first] = blocks, 1
        for u in order:
            for v in adjacent[u]:
                if v not in part:
                    part[v], sign[v] = blocks, -sign[u]
                    order.append(v)
                assert sign[v] == -sign[u]
        blocks += 1
    for flips in product((-1, 1), repeat=blocks):
        chi = [sign[v] * flips[part[v]] for v in range(n)]
        if chi[s] == 1:
            yield chi


def check_atom_cuts(n, edges, colors, s, marked):
    other_sites = [v for v in range(n) if v != s]
    checks = 0
    for chi in phases(n, edges, colors, marked, s):
        for mask in range(1, 2**(n - 1) - 1):
            shore = {v for i, v in enumerate(other_sites) if mask >> i & 1}
            positive = sum(v in shore for v in edges[marked])
            negative = 0
            capacity = 0
            for i, ((u, v), color) in enumerate(zip(edges, colors)):
                if s in (u, v):
                    inside = (v if u == s else u) in shore
                    if color == colors[marked]:
                        positive += inside
                    else:
                        negative += inside
                elif i != marked and ((u in shore) != (v in shore)):
                    if color == colors[marked]:
                        capacity += 6
                    else:
                        capacity += 1 if chi[u if u in shore else v] == 1 else 11
            assert 2 * positive - 3 * negative <= capacity
            checks += 1
    return checks


def check_graph(n, edges, atom=False):
    colors = coloring(n, edges)
    equal_fails, all_roots, all_cuts = set(), 0, 0
    for marked, (u, v) in enumerate(edges):
        subdivided = edges[:marked] + edges[marked + 1:] + [(u, n), (n, v)]
        for s in range(n):
            demand = [0] * (n + 1)
            demand[s], demand[n] = 3, -3
            arms = {tuple(stars[n]) for _, stars in flows(n + 1, subdivided, demand)
                    if stars[s] == [1, 1, 1]}
            assert arms
            all_roots += 1
            if s not in (u, v):
                if (1, 1) not in arms:
                    equal_fails.add((s, (u, v)))
                if atom:
                    assert (1, 1) in arms
                    all_cuts += check_atom_cuts(n, edges, colors, s, marked)
    return all_roots, all_cuts, equal_fails


if __name__ == "__main__":
    check_danger_table()
    k4 = list(combinations(range(4), 2))
    k33 = [(a, b) for a in range(3) for b in range(3, 6)]
    mobius = [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)]
    total_roots, total_cuts = 0, 0
    for n, edges in ((2, [(0, 1)] * 3), (4, k4), (6, k33), (8, mobius)):
        roots, cuts, failed_equal = check_graph(n, edges, atom=True)
        assert not failed_equal
        total_roots += roots
        total_cuts += cuts
    triangle = [(0, 1), (1, 2), (2, 0)]
    prism = triangle + [(a + 3, b + 3) for a, b in triangle] + [(i, i + 3) for i in range(3)]
    two_sum = k4[1:] + [(a + 4, b + 4) for a, b in k4[1:]] + [(0, 4), (1, 5)]
    for n, edges, witness in ((6, prism, (0, (4, 5))), (8, two_sum, (2, (4, 6)))):
        roots, _, failed_equal = check_graph(n, edges)
        assert witness in failed_equal
        total_roots += roots
    print(f"All {total_roots} rooted tests and {total_cuts} signed cut inequalities passed.")
    print("Both nonincident equal-arms obstructions verified.")

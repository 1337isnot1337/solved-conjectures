"""Check the minimum number of monochromatic trails and all maximum shores."""

from itertools import combinations, product


def physical_trails(edges, stars, pairs):
    continued = {}
    for vertex, local in enumerate(pairs):
        for first, second in local:
            continued[vertex, first] = second
            continued[vertex, second] = first
    used = set()

    def walk(vertex, edge):
        vertices = [vertex]
        while edge not in used:
            used.add(edge)
            first, second = edges[edge]
            vertex = second if vertex == first else first
            vertices.append(vertex)
            edge = continued.get((vertex, edge))
            if edge is None:
                break
        return vertices

    opens = []
    closed = []
    for vertex, star in enumerate(stars):
        for edge in star:
            if edge not in used and (vertex, edge) not in continued:
                opens.append(walk(vertex, edge))
    for edge, (vertex, _) in enumerate(edges):
        if edge not in used:
            closed.append(walk(vertex, edge))
    return opens, closed


def side(shore, vertex):
    return (shore >> vertex) & 1


def check(name, order, edges):
    stars = [[i for i, pair in enumerate(edges) if v in pair] for v in range(order)]
    assert all(len(star) == 5 for star in stars)
    widths = [sum(side(shore, u) != side(shore, v) for u, v in edges)
              for shore in range(1 << order)]
    cases = []
    for red_vertices in combinations(range(order), order // 2):
        if 0 not in red_vertices:
            continue  # Complementary bisections give the same test.
        red = sum(1 << v for v in red_vertices)
        gaps = [3 * (2 * (s & red).bit_count() - s.bit_count()) - w
                for s, w in enumerate(widths)]
        optimum = max(gaps)
        shores = [s for s, gap in enumerate(gaps) if gap == optimum]
        cases.append((red, optimum, shores))

    observed = {red: len(edges) + 1 for red, _, _ in cases}
    optimal_states = 0
    for pairs in product(*(combinations(star, 2) for star in stars)):
        opens, closed = physical_trails(edges, stars, [[pair] for pair in pairs])
        for red, optimum, shores in cases:
            bad = [trail for trail in opens if side(red, trail[0]) == side(red, trail[-1])]
            observed[red] = min(observed[red], len(bad))
            if len(bad) != optimum:
                continue
            optimal_states += 1
            for shore in shores:
                for trail in opens + closed:
                    visits = [side(shore, v) for v in trail]
                    changes = sum(a != b for a, b in zip(visits, visits[1:]))
                    assert changes == (visits[0] != visits[-1])
                    if changes:
                        inside, outside = (trail[0], trail[-1]) if visits[0] else (trail[-1], trail[0])
                        assert side(red, inside) == 1 and side(red, outside) == 0
                for trail in bad:
                    assert all(side(shore, v) == side(red, trail[0]) for v in trail)
    assert all(observed[red] == gap for red, gap, _ in cases)
    print(f"{name}: {10**order} states, deficits {list(observed.values())}, "
          f"{optimal_states} optimal state/bisection pairs")



def check_critical_edge():
    # Start from K4 without 01. Attach a two-port at each old vertex by a
    # directed triangle whose middle edge has four parallel copies.
    edges = [(2, 0), (0, 3), (2, 1), (1, 3), (2, 3)]
    stars = [[] for _ in range(12)]
    pairs = [[] for _ in range(12)]
    for v in range(4):
        a, b = 4 + 2 * v, 5 + 2 * v
        i = len(edges)
        edges.extend([(v, a)] + [(a, b)] * 4 + [(b, v)])
        pairs[a] = [(i, i + 1)]
        pairs[b] = [(i + 2, i + 5)]
        if v < 2:
            pairs[v] = [(2 * v, i), (i + 5, 2 * v + 1)]
        elif v == 2:
            pairs[v] = [(i + 5, 4)]
        else:
            pairs[v] = [(4, i)]
    for i, (u, v) in enumerate(edges):
        stars[u].append(i)
        stars[v].append(i)
    opens, closed = physical_trails(edges, stars, pairs)
    assert not closed and len(opens) == 15
    vertices = list(range(2, 12))
    abstract = [(t[0], t[-1]) for t in opens]
    red = {2, 4, 6, 8, 10}
    assert all((u in red) != (v in red) for u, v in abstract)
    at_u = [i for i, trail in enumerate(opens) if 0 in trail]
    at_v = [i for i, trail in enumerate(opens) if 1 in trail]
    assert len(at_u) == len(at_v) == 2
    for x in at_u:
        for y in at_v:
            assert x != y
            # No physical choice of these two passive passages selects a bond.
            seen = {vertices[0]}
            for _ in vertices:
                for i, (u, v) in enumerate(abstract):
                    if i not in (x, y) and (u in seen or v in seen):
                        seen.update((u, v))
            assert seen == set(vertices)
    for extra in (0, 1):
        signs = red | {extra}
        gap = max(3 * sum(1 if v in signs else -1 for v in range(12) if side(s, v))
                  - sum(side(s, u) != side(s, v) for u, v in [*edges, (0, 1)])
                  for s in range(1 << 12))
        assert gap == 2
    print("Punctured K4 with four attached two-ports: two optimal bisections,"
          " four surviving passage choices")


if __name__ == "__main__":
    check_critical_edge()
    check("Five parallel edges", 2, [(0, 1)] * 5)
    check("Tripled diagonals of a four-cycle", 4,
          [(0, 1), (1, 2), (2, 3), (3, 0)] + [(0, 2), (1, 3)] * 3)
    check("Two four-edge bundles", 4,
          [(0, 1), (2, 3)] * 4 + [(0, 2), (1, 3)])

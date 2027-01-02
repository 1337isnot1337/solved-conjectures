"""Verify all parity obstructions on the physical six-wire layer graph."""

from itertools import product


def factorization(n):
    rounds = []
    for r in range(n - 1):
        pairs = [(n - 1, r)]
        pairs.extend(((r + i) % (n - 1), (r - i) % (n - 1))
                     for i in range(1, n // 2))
        assert sorted(v for e in pairs for v in e) == list(range(n))
        rounds.append(pairs)
    assert len({frozenset(e) for row in rounds for e in row}) == n * (n - 1) // 2
    return rounds


def physical_graph(m):
    n = 3 * m
    first = factorization(n)
    layers = first + first[::-1]
    colors = [{0, 1, 2} for _ in range(2 * m + len(layers) * n)]
    states = [[e % 3 for e in range(n)]]
    hole_colors = []
    for matching in first:
        before = states[-1]
        after = before.copy()
        row = []
        for a, b in matching:
            old_a, old_b = before[a], before[b]
            shade = min({0, 1, 2} - {old_a, old_b})
            after[a] = 3 - old_a - shade
            after[b] = 3 - old_b - shade
            row.append(shade)
        hole_colors.append(row)
        states.append(after)
    states.extend(states[-2::-1])
    hole_colors += hole_colors[::-1]

    def site(layer, wire):
        return 2 * m + n * layer + wire

    def color_edge(a, b, color):
        colors[a].remove(color)
        colors[b].remove(color)

    ordinary = []
    for edge in range(n):
        source, initial_color = divmod(edge, 3)
        sink = m + (source + initial_color) % m
        wire = [source] + [site(i, edge) for i in range(len(layers))] + [sink]
        for i, (a, b) in enumerate(zip(wire, wire[1:])):
            ordinary.append((a, b, edge, i))
            color_edge(a, b, states[i][edge])
    holes = []
    for i, matching in enumerate(layers):
        for (a, b), shade in zip(matching, hole_colors[i]):
            pair = (site(i, a), site(i, b))
            holes.append(pair)
            color_edge(*pair, shade)
    assert not any(colors)
    edges = [(a, b) for a, b, _, _ in ordinary] + holes
    assert len({frozenset(e) for e in edges}) == len(edges)
    assert len({v for e in holes for v in e}) == 2 * len(holes)
    return first, ordinary, holes, site


def verify_small():
    m = 2
    n = 3 * m
    rounds, ordinary, holes, site = physical_graph(m)
    masks = 0
    for initial in product((0, 1), repeat=n):
        # On a legal mask the source degree and final sink degree are even.
        even_sources = all(sum(initial[3*s:3*s+3]) % 2 == 0 for s in range(m))
        even_sinks = all(sum(initial[e] for e in range(n)
                             if (e // 3 + e % 3) % m == t) % 2 == 0 for t in range(m))
        masks += int(even_sources and even_sinks)
        across = [sum(initial[a] != initial[b] for a, b in row) for row in rounds]
        assert sum(across) == sum(initial) * (n - sum(initial)) <= 9
        layer = across.index(min(across))
        shore = set(range(m))
        shore.update(site(i, e) for i in range(layer) for e in range(n))
        for a, b in rounds[layer]:
            if initial[a] == initial[b] == layer % 2:
                shore.update((site(layer, a), site(layer, b)))
        assert not any((a in shore) != (b in shore) for a, b in holes)
        assert not any(a not in shore and b in shore for a, b, _, _ in ordinary)
        crossing = [(e, i) for a, b, e, i in ordinary if a in shore and b not in shore]
        odd = sum((initial[e] + i) % 2 for e, i in crossing)
        assert len(crossing) == n and odd == n - min(across)
        assert odd > 2 * m
    assert masks == 8
    print("64-vertex simple cubic graph: proper edge coloring and physical violating "
          "shores for all 64 starting assignments, including all 8 admissible parity masks.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify_small()
    physical_graph(14)
    assert 13**2 > 4 * 40 and 3 * 13 < 41
    print("3472-vertex base: 41 first-layer matchings verified to factor K42, "
          "and all colors checked in the 82-layer physical graph.")

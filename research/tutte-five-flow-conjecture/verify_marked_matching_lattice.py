"""Check projected matching differences and actual five-field scalar obstructions."""

from itertools import combinations, product

from verify_odd_cut_turn_layers import circuits, edge, oriented, signed_intervals


def binary_span(rows):
    space = {0}
    for row in rows:
        space.update(x ^ row for x in tuple(space))
    return space


def matching_masks(n, edges):
    result = []
    for indices in combinations(range(len(edges)), n // 2):
        if len({v for i in indices for v in edges[i]}) == n:
            result.append(sum(1 << i for i in indices))
    return result


def cut_masks(n, edges):
    stars = [sum(1 << i for i, e in enumerate(edges) if v in e) for v in range(n)]
    return binary_span(stars), stars


def check_projections(n, edges):
    cuts, stars = cut_masks(n, edges)
    matchings = matching_masks(n, edges)
    cycles = [x for x in range(1 << len(edges)) if
              all((x & star).bit_count() % 2 == 0 for star in stars)]
    for p in range(1, 1 << len(edges)):
        rows = [m & p for m in matchings]
        differences = binary_span(x ^ rows[0] for x in rows)
        even_projections = {x & p for x in cycles if x.bit_count() % 2 == 0}
        assert differences == even_projections
        assert len({x & p for x in cycles}) <= 2 * len(differences)
        assert any(x not in cuts for x in rows)
    return (1 << len(edges)) - 1


def check_petersen():
    rims = [[0, 1, 2, 3, 4], [5, 7, 9, 6, 8]]
    spokes = {(i, i + 5) for i in range(5)}
    rim = {edge(c[i - 1], c[i]) for c in rims for i in range(5)}
    edges = sorted(rim | spokes)
    cuts, _ = cut_masks(10, edges)
    matchings = matching_masks(10, edges)
    assert len(matchings) == 6 and all(m in cuts for m in matchings)

    f = next(oriented(circuits(rim)))
    rows = []
    for missing in sorted(spokes):
        kept = spokes - {missing}
        ends = {v for e in kept for v in e}
        for phases in product((0, 1), repeat=2):
            native_edges = set(kept)
            for circle, phase in zip(rims, phases):
                native_edges |= signed_intervals(circle, ends, phase)
            for l in oriented(circuits(native_edges)):
                row = [2 * f.get(e, 0) + l.get(e, 0) for e in edges]
                assert {e for e, a in zip(edges, row) if a == 0} == {missing}
                rows.append((missing, row))

    obstructed = 0
    for (o, a), (y, b) in combinations(rows, 2):
        if o == y:
            continue
        labels = {None if v == 0 else u * pow(v, -1, 5) % 5 for u, v in zip(a, b)}
        no_scalar = all(any((c * u + d * v) % 5 == 0 for u, v in zip(a, b))
                        for c, d in [(1, d) for d in range(5)] + [(0, 1)])
        assert no_scalar == (len(labels) == 6)
        for sign, killed in [(1, {(1, 2), (3, 1)}), (-1, {(2, 1), (1, 3)})]:
            for e, u, v in zip(edges, a, b):
                if e in spokes:
                    assert (u + 2 * sign * v) % 5
                else:
                    assert ((u + 2 * sign * v) % 5 == 0) == ((u * f[e], v * f[e]) in killed)
        obstructed += no_scalar
    assert len(rows) == 50 and obstructed == 870
    return obstructed


if __name__ == "__main__":
    prism_edges = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5),
                   (0, 3), (1, 4), (2, 5)]
    marked = check_projections(4, list(combinations(range(4), 2)))
    marked += check_projections(6, prism_edges)
    failed = check_petersen()
    print(f"{marked} nonempty marked sets, all six Petersen cut matchings, "
          f"{failed} obstructed scalar pairs with multiplicity")

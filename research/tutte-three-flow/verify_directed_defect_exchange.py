"""Check the cut criterion, minimum switch counts and neutral wire reduction."""

from itertools import combinations, product
from math import comb


def flows(order, edges):
    result = []
    for signs in product((1, -1), repeat=len(edges)):
        divergence = [0] * order
        for (u, v), sign in zip(edges, signs):
            divergence[u] += sign
            divergence[v] -= sign
        if all(value % 3 == 0 for value in divergence):
            result.append((signs, tuple(divergence)))
    return result


def reach(edges, start):
    reached = {start}
    while True:
        larger = reached | {v for u, v in edges if u in reached}
        if larger == reached:
            return reached
        reached = larger


def connected(side, edges):
    inside = [(u, v) for u, v in edges if u in side and v in side]
    return bool(side) and reach(inside + [(v, u) for u, v in inside], min(side)) == side


def check_physical(name, order, edges):
    u, v = edges[0]
    vertices = set(range(order))
    shores = [set(s) for k in range(1, order) for s in combinations(vertices, k)]
    bonded = [connected(s, edges) and connected(vertices - s, edges) for s in shores]
    widths = [sum((x in s) != (y in s) for x, y in edges) for s in shores]
    assert min(widths) >= 4
    solutions = flows(order, edges)
    starts = flows(order, edges[1:])
    defective = tests = minimal = 0

    for signs, base in starts:
        oriented = [pair if sign == 1 else pair[::-1] for pair, sign in zip(edges[1:], signs)]
        sigma = list(base)
        sigma[u], sigma[v] = 3, -3
        red = {i for i in vertices if sigma[i] == 3}
        blue = vertices - red
        max_shores = [s for s, width in zip(shores, widths) if sum(sigma[i] for i in s) - width == 2]
        assert bool(max_shores) == (u not in reach(oriented, v))
        if max_shores:
            defective += 1
            assert set.intersection(*max_shores) == reach([(y, x) for x, y in oriented], u)
            assert vertices - set.union(*max_shores) == reach(oriented, v)

        # Reserve bit 0 for the mandatory distinguished copy, bit 1 for its optional twin.
        masks = []
        for final, div in solutions:
            mask = 1 if final[0] == 1 else 3
            mask |= sum((a != b) << (i + 2) for i, (a, b) in enumerate(zip(signs, final[1:])))
            masks.append((mask, sum(a != b for a, b in zip(sigma, div))))
        for double in (False, True):
            eligible = [(m, t) for m, t in masks if double or not (m & 2)]
            atoms = [(m, t) for m, t in eligible if not any(a != m and a & m == a for a, _ in eligible)]
            assert min(t for _, t in eligible) == min(t for _, t in atoms)
            for mask, distance in atoms:
                arcs = [(u, v)] * (1 + bool(mask & 2))
                arcs += [edge for i, edge in enumerate(oriented) if mask & (1 << (i + 2))]
                sites = set().union(*(set(edge) for edge in arcs))
                assert connected(sites, arcs)
                assert distance == sum(sum((x == i) - (y == i) for x, y in arcs) != 0 for i in sites)
                cycle = any(x in reach(arcs, y) for x, y in arcs)
                assert cycle == (distance == 0)
                minimal += 1

            for positive, negative in product(red, blue):
                target = list(sigma)
                target[positive], target[negative] = -3, 3
                actual = any(tuple(target) == div and (double or f[0] == 1) for f, div in solutions)
                failing = []
                for i, s in enumerate(shores):
                    outgoing = sum(x in s and y not in s for x, y in oriented)
                    upper = outgoing + (1 + double) * (u in s and v not in s) - (v in s and u not in s)
                    if upper < 3 * ((positive in s) - (negative in s)):
                        failing.append(i)
                assert actual == (not failing)
                assert not failing or any(bonded[i] for i in failing)
                if max_shores and all(positive in s and negative not in s for s in max_shores):
                    assert all(positive in shores[i] and negative not in shores[i] for i in failing)
                tests += 1
    print(f"{name}: {len(starts)} punctures, {defective} with deficit two, "
          f"{tests} exchange tests, {minimal} minimal witnesses")


def check_wires():
    width = 4
    exchanges = list(combinations(range(width), 2))
    masks = range(1 << width)
    diagonal = {(s, s) for s in masks}

    def extend(relation, switch):
        i, j = switch
        result = set(relation)
        for a, b in relation:
            if ((b >> i) ^ (b >> j)) & 1:
                result.add((a, b ^ (1 << i) ^ (1 << j)))
        return result

    def truth_table(network):
        permutations = {tuple(range(width))}
        for i, j in network:
            extra = set()
            for order in permutations:
                swapped = list(order)
                swapped[i], swapped[j] = swapped[j], swapped[i]
                extra.add(tuple(swapped))
            permutations |= extra
        return {(s, sum(((s >> src) & 1) << out for out, src in enumerate(p)))
                for s in masks for p in permutations}

    cases = list(product(exchanges, repeat=4)) + [exchanges * 20]
    removed = 0
    for network in cases:
        relation = diagonal
        kept = []
        for switch in network:
            updated = extend(relation, switch)
            if updated != relation:
                kept.append(switch)
            relation = updated
        assert relation == truth_table(network) == truth_table(kept)
        assert len(kept) <= comb(2 * width, width) - 2**width
        removed += len(network) - len(kept)
    print(f"{len(cases)} wire networks, {removed} redundant switches removed")


def boundary_signatures(edges, sites):
    """Enumerate all boundary assignments, imposing conservation only away from sites."""
    signatures = set()
    for signs in product((1, -1), repeat=len(edges)):
        interior = {}
        ports = []
        for (x, y), sign in zip(edges, signs):
            for end, value in ((x, sign), (y, -sign)):
                if end in sites:
                    ports.append(value)
                else:
                    interior[end] = interior.get(end, 0) + value
        if all(value % 3 == 0 for value in interior.values()):
            signatures.add(tuple(ports))
    return signatures


def cut_table(edges, sites):
    vertices = sorted(set().union(*(set(edge) for edge in edges)))
    result = {}
    for k in range(len(vertices) + 1):
        for part in combinations(vertices, k):
            shore = set(part)
            labels = frozenset(shore & sites)
            width = sum((x in shore) != (y in shore) for x, y in edges)
            result[labels] = min(result.get(labels, width), width)
    return result


def check_quartic_replacements():
    leaves = set(range(6))
    star = [(i, 6) for i in range(6)]
    triangle = [(i, 6 + i // 2) for i in range(6)] + [(6, 7), (7, 8), (8, 6)]
    balanced = set(product((-1, 1), repeat=6))
    balanced = {signs for signs in balanced if sum(signs) == 0}
    assert boundary_signatures(triangle, leaves) == balanced
    assert cut_table(star, leaves) == cut_table(triangle, leaves)
    # Keep both original exterior incidences in their order, including the loop case.
    for end in (0, 1):
        kept = [(0, 1)] * 4
        before = kept + [(0, 2), (3, end)] + [(2, 3)] * 3
        after = kept + [(0, end)]
        assert boundary_signatures(before, {0, 1}) == boundary_signatures(after, {0, 1})
        assert cut_table(before, {0, 1}) == cut_table(after, {0, 1})
        assert cut_table(after, {0, 1})[frozenset({0})] >= 4
    print("64 labeled bag cuts, 20 balanced six-port traces, two exact two-cut excisions")


if __name__ == "__main__":
    check_physical("K6", 6, list(combinations(range(6), 2)))
    check_physical("two three-vertex shores", 6,
                   [(0, 3)] + 2 * [(0, 1), (0, 2), (3, 4), (3, 5)] + 3 * [(1, 4), (2, 5)])
    check_wires()
    check_quartic_replacements()

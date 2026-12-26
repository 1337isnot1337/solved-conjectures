"""Replay the anchor incidence count, affine propagation and chord-routing bounds."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

from verify_triangle_tree_boundary_paths import triangle_trees


def check_anchors():
    for t, s in product((-1, 1), repeat=2):
        assert {x % 3 for x in (0, t, t + s, s, 0)} == {0, 1, 2}
    for n in range(8, 13):
        singles = Counter()
        doubles = Counter()
        for anchors in combinations(range(n), 5):
            gaps = [frozenset(range(a, b)) for a, b in zip(anchors, anchors[1:])]
            singles[frozenset.union(*gaps)] += 1
            doubles[gaps[0] | gaps[2]] += 1
            doubles[gaps[1] | gaps[3]] += 1
        assert not singles.keys() & doubles.keys()
        assert max(singles.values()) == comb(n - 2, 3)
        assert max(doubles.values()) <= 2 * n
    assert 77 * max(comb(38, 3), 80) < comb(40, 5)



def check_reference_caps():
    units = (1, 2)
    for currents in product(units, repeat=3):
        totals = tuple((currents[i] - currents[i - 1]) % 3 for i in range(3))
        if sum(i * totals[i] for i in range(3)) % 3 == 0:
            assert totals == (0, 0, 0)

    for a, b in product(units, repeat=2):
        shifts = (a, b, 0)
        sums = {sum(choice) % 3 for k in (1, 2) for choice in combinations(shifts, k)}
        assert sums == {0, 1, 2}
    for s, x, t in product(units, units, range(3)):
        assert (-s * t + s * (t - x)) % 3 != 0

    for a, b, c, side in product(range(3), range(3), range(3), units):
        h = (a + b + c) % 3
        count = 0
        for x, y, z in product(units, repeat=3):
            for u in range(3):
                if (y + z + u) % 3 != x:
                    continue
                if h == 0:
                    compatible = u == 0 and (x + y + z + x) % 3 == 0
                elif h == side:
                    compatible = (u + x) % 3 == 0 and (y + z + x) % 3 == 0
                else:
                    compatible = (x + y) % 3 == 0 and u != 0 and (z + x + u) % 3 == 0
                if compatible:
                    count += 1
                    assert (a * x + b * (y + z) + (b + side) * u + c * x) % 3 == 0
        assert count
    for x, u in product(range(3), units):
        if (x + u) % 3 and (x - u) % 3:
            assert x == 0

    apex = (0, 0, 1)
    for sides in product((0, 1), repeat=3):
        reference = [(u - d) % 3 for u, d in zip(apex, sides)]
        increments = [2 * d - 1 for d in sides]
        for singleton_count in (2, 3):
            singleton = range(singleton_count)
            masks = range(1 << singleton_count)
            targets = set()
            for mask in masks:
                wired = [i for i in singleton if mask & (1 << i)]
                if len(wired) == singleton_count or (singleton_count == 3 and not wired):
                    continue
                coefficient = (sum(reference) - sum(increments[i] for i in wired)) % 3
                targets.add(bool(coefficient))
                for common in units:
                    for wire_values in product(units, repeat=len(wired)):
                        other = [0] * 3
                        for i, value in zip(wired, wire_values):
                            other[i] = value
                        central = [(common - other[i]) % 3 for i in range(3)]
                        if any(central[i] == 0 for i in singleton):
                            continue
                        moment = sum(reference[i] * central[i]
                                     + (reference[i] + increments[i]) * other[i]
                                     for i in range(3))
                        assert moment % 3 == coefficient * common % 3
            assert True in targets
            if singleton_count == 3:
                assert False in targets


def auxiliary_tree(faces, colors, color):
    adj = defaultdict(list)
    for label, face in enumerate(faces):
        apex = next(v for v in face if colors[v] == color)
        opposite = tuple(v for v in face if v != apex)
        adj[apex].append((opposite, label))
        adj[opposite].append((apex, label))
    return adj


def check_affine(faces, colors, color, adj):
    for label, face in enumerate(faces):
        potential = [0, 0, int(label == 0)]
        for j, (a, b, v) in enumerate(faces[1:], start=1):
            assert v == len(potential)
            potential.append((int(j == label) - potential[a] - potential[b]) % 3)
        apex = next(v for v in face if colors[v] == color)
        for child, _ in adj[apex]:
            stack = [(child, apex)]
            sites = set()
            while stack:
                v, parent = stack.pop()
                for w, j in adj[v]:
                    if w != parent:
                        stack.append((w, v))
                    if isinstance(v, int):
                        sites.update(faces[j])
            assert any(all((a * colors[v] + b) % 3 == potential[v] for v in sites)
                       for a, b in product(range(3), repeat=2))


def chord_routes(adj):
    for start in adj:
        if not isinstance(start, int):
            continue
        stack = [([start], 0)]
        while stack:
            path, mask = stack.pop()
            v = path[-1]
            if isinstance(v, int) and v > start:
                real_path = [node if isinstance(node, int) else min(node) for node in path]
                yield mask, real_path[1:-1]
            for w, j in adj[v]:
                if not mask & (1 << j):
                    stack.append((path + [w], mask | (1 << j)))


def check_routing(faces, routes, order):
    def extend(first, used, loads):
        assert max(loads) <= 2
        assert all(3 + sum(loads[v] for v in f) <= 8 for f in faces)
        count = 1
        for j in range(first, len(routes)):
            mask, interior = routes[j]
            if mask & used:
                continue
            new_loads = loads.copy()
            for v in interior:
                new_loads[v] += 1
            count += extend(j + 1, used | mask, new_loads)
        return count

    return extend(0, 0, [0] * order)


def check_trees():
    trees = routings = 0
    for n in range(3, 8):
        for faces, edges, colors in triangle_trees(n):
            if any(sum(v in e for e in edges) > 5 for v in range(n)):
                continue
            routes = []
            for color in range(3):
                adj = auxiliary_tree(faces, colors, color)
                check_affine(faces, colors, color, adj)
                routes.extend(chord_routes(adj))
            routings += check_routing(faces, routes, n)
            trees += 1
    return trees, routings


if __name__ == '__main__':
    check_anchors()
    check_reference_caps()
    trees, routings = check_trees()
    print(f'Anchor trace bounds hold; checked affine components on {trees} triangle-trees')
    print(f'{routings} face-disjoint chord systems meet the expanded-bag bound')
    print('Reference caps, two marked colors and the three mixed socket wirings passed')

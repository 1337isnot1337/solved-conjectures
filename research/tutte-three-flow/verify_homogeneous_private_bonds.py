"""Verify the two-sheet homogeneous banks on physical torus coordinates."""

from itertools import combinations, product
from math import gcd


def neighbors(v, modulus):
    x, y, sheet = v
    step = (1, 10)[sheet]
    return {
        ((x + step) % modulus, y, sheet), ((x - step) % modulus, y, sheet),
        (x, (y + step) % modulus, sheet), (x, (y - step) % modulus, sheet),
        (x, y, 1 - sheet),
    }


def make_bank(root, direction, is_grid, modulus):
    x, y, layer = root
    if is_grid:
        templates = ((layer, [(direction, 0), (2 * direction, 1)]),
                     (1 - layer, [(0, 0), (direction, 1)]))
    else:
        templates = ((layer, [(-1, 0), (-2, 1), (1, 0), (2, 1)]),)
    centers = set()
    for sheet, offsets in templates:
        step = (1, 10)[sheet]
        centers.update(((x + step * i) % modulus, (y + step * j) % modulus, sheet)
                       for i, j in offsets)
    bank = centers | set().union(*(neighbors(v, modulus) for v in centers))
    return centers, bank


def components(adjacency):
    remaining = set(adjacency)
    result = []
    while remaining:
        start = remaining.pop()
        part = {start}
        todo = [start]
        while todo:
            fresh = adjacency[todo.pop()] & remaining
            remaining.difference_update(fresh)
            part.update(fresh)
            todo.extend(fresh)
        result.append(part)
    return result


def check_punctured_bank(root, other, centers, bank, modulus):
    internal = {v: neighbors(v, modulus) & bank for v in bank}
    assert len(bank) == 19 and len(centers) == 4 and len(internal[root]) == 2
    assert len(components(internal)) == 1
    assert all(len(internal[v]) == 5 for v in centers)
    assert all((u in centers) != (v in centers) for u in bank for v in internal[u])
    boundary = sum(5 - len(internal[v]) for v in bank)
    assert boundary == 55 and other in neighbors(root, modulus) - bank

    # Orient each unicyclic component toward its cycle, then around the cycle.
    remaining = {v: internal[v] - {root} for v in bank if v != root}
    parts = components(remaining)
    assert len(parts) == 2 and all(sum(len(remaining[v]) for v in part) == 2 * len(part)
                                   for part in parts)
    tails = {frozenset((root, v)): root for v in internal[root]}
    leaves = [v for v in remaining if len(remaining[v]) == 1]
    while leaves:
        v = leaves.pop()
        u, = remaining.pop(v)
        tails[frozenset((u, v))] = v
        remaining[u].remove(v)
        if len(remaining[u]) == 1:
            leaves.append(u)
    for cycle in components(remaining):
        assert all(len(remaining[v]) == 2 for v in cycle)
        v = start = next(iter(cycle))
        prev = None
        while True:
            u = next(x for x in remaining[v] if x != prev)
            tails[frozenset((u, v))] = v
            prev, v = v, u
            if v == start:
                break
    divergence = {v: 5 - len(internal[v]) - (v == root) for v in bank}
    for edge, owner in tails.items():
        center, = edge & centers
        outside, = edge - centers
        sign = 1 if owner in centers else -1
        divergence[outside] += sign
        divergence[center] -= sign
    assert divergence[root] == 0
    assert all(divergence[v] == 3 for v in bank if v != root)


def check_complement(bank, modulus):
    # A column-convex patch plus isolated deletions with intact surrounding
    # rings leaves a connected torus. Work in each sheet's native coordinates.
    for layer, step in enumerate((1, 10)):
        inv = pow(step, -1, modulus)
        removed = {(x * inv % modulus, y * inv % modulus) for x, y, s in bank if s == layer}
        adj = {v: {((v[0] + dx) % modulus, (v[1] + dy) % modulus)
                   for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))} & removed
               for v in removed}
        parts = components(adj)
        patches = [block for block in parts if len(block) > 1]
        assert len(patches) <= 1
        patch = patches[0] if patches else set()
        assert len({y for _, y in patch}) < modulus
        for x in {x for x, _ in patch}:
            column = {y for sx, y in patch if sx == x}
            assert sum((y - 1) % modulus not in column for y in column) == 1
        for x, y in removed - patch:
            for dx, dy in product(range(-2, 3), repeat=2):
                if 0 < abs(dx) + abs(dy) <= 2:
                    assert ((x + dx) % modulus, (y + dy) % modulus) not in removed
    assert len(bank) < modulus * modulus


def check_quotient_flow():
    for x, y, layer in product(range(3), range(3), range(2)):
        # In a triangle residue 2 is a source, 1 is a sink, and 0 is neutral.
        order = {2: 0, 0: 1, 1: 2}
        total = 0
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            here = x + y if dx else 1 - x - y
            there = here + dx if dx else here - dy
            total += 1 if order[here % 3] < order[there % 3] else -1
        total = total - 1 if layer == 0 else 1 - total
        assert total % 3 == 0


def check_defects():
    failed = 0
    pairs = [(i, i + 1) for i in range(0, 10, 2)]
    for positive in combinations(range(10), 5):
        plus = set(positive)
        same_plus = [set(p) for p in pairs if set(p) <= plus]
        same_minus = [set(p) for p in pairs if set(p).isdisjoint(plus)]
        assert len(same_plus) == len(same_minus)
        for mask in range(1 << 10):
            shore = {i for i in range(10) if mask >> i & 1}
            k = sum((u in shore) != (v in shore) for u, v in pairs)
            if k and 3 * (2 * len(shore & plus) - len(shore)) > 5 * k:
                assert 3 * (sum(p <= shore for p in same_plus)
                            - sum(p <= shore for p in same_minus)) > k
                assert 3 * (sum(p.isdisjoint(shore) for p in same_minus)
                            - sum(p.isdisjoint(shore) for p in same_plus)) > k
                assert 5 * k < 15 * len(same_plus)
                failed += 1
    return failed



def connectivity_at_least(adjacency, bound):
    # Each augmenting path crosses every terminal cut with residual capacity.
    source = min(adjacency)
    for target in adjacency:
        if target == source:
            continue
        residual = {v: {u: 1 for u in nbrs} for v, nbrs in adjacency.items()}
        for _ in range(bound):
            todo = [source]
            pred = {source: None}
            for v in todo:
                if target in pred:
                    break
                for u, capacity in residual[v].items():
                    if capacity and u not in pred:
                        pred[u] = v
                        todo.append(u)
            if target not in pred:
                return False
            u = target
            while u != source:
                v = pred[u]
                residual[v][u] -= 1
                residual[u][v] += 1
                u = v
    return True


def check_failed_extension():
    # Banks use consecutive labels 0..18 and 19..37. Each group of nine
    # consists of two centers, two shared neighbors, and five pendant sites.
    bank_size = 19
    exterior = 38
    graph = {v: set() for v in range(74)}

    def add(u, v):
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)

    def add_end(root, parity):
        centers = []
        for branch in (root + 1, root + 10):
            c, d = branch, branch + 1
            centers.extend([c, d])
            add(root, c)
            for shared in (branch + 2, branch + 3):
                add(c, shared)
                add(d, shared)
            for leaf in range(branch + 4, branch + 9):
                add(c if leaf < branch + 6 else d, leaf)
        sockets = [v for v in range(root, root + bank_size)
                   for _ in range(5 - len(graph[v]))]
        assert len(sockets) == 54
        for i, v in enumerate(sockets):
            add(v, exterior + 2 * (i % 18) + parity)
        return centers

    add(0, 19)
    left = add_end(0, 0)
    right = add_end(19, 1)
    for i in range(36):
        add(exterior + i, exterior + (i + 1) % 36)
    assert all(len(nbrs) == 5 for nbrs in graph.values())
    left_color = (set(range(19)) - set(left)) | set(right) | set(range(39, 74, 2))
    assert all((u in left_color) != (v in left_color)
               for u, nbrs in graph.items() for v in nbrs)
    assert connectivity_at_least(graph, 5)

    # Give bare currents from every majority site to both its centers and
    # every exterior socket, then reverse the selected internal incidences.
    outgoing = {v: set() for v in graph}
    for root, centers in ((0, left), (19, right)):
        bank = set(range(root, root + bank_size))
        for v in bank - set(centers):
            outgoing[v].update(graph[v] - {0, 19})
        # Orient each bare square cyclically so each center omits one of the
        # two shared incidences. All pendant and both root incidences flip.
        for c, d in (centers[:2], centers[2:]):
            for center, omitted in ((c, c + 2), (d, c + 3)):
                for v in graph[center] - {omitted}:
                    outgoing[v].remove(center)
                    outgoing[center].add(v)
    for i in range(36):
        outgoing[exterior + i].add(exterior + (i + 1) % 36)
    for u, nbrs in graph.items():
        for v in nbrs:
            assert ((v in outgoing[u]) + (u in outgoing[v])) == ({u, v} != {0, 19})
    for root in (0, 19):
        # Splice each incoming center to one outgoing exterior neighbor.
        outs = sorted(outgoing[root])
        ins = sorted(graph[root] - set(outs) - {0, 19})
        assert len(ins) == len(outs) == 2
        for u, v in zip(ins, outs):
            add(u, v)
            outgoing[u].remove(root)
            outgoing[u].add(v)
    for root in (0, 19):
        for v in graph[root]:
            graph[v].remove(root)
        del graph[root]
    assert connectivity_at_least(graph, 4)
    for v, nbrs in graph.items():
        divergence = 2 * len(outgoing[v]) - len(nbrs)
        assert divergence == (3 if v < exterior else -3)
    # The two disjoint banks have one common physical edge, and either
    # choice of its positive end makes that bank violate the width 55 cut.
    assert 3 * (18 + 1) > 55 >= 3 * (18 - 1)


def run():
    check_quotient_flow()
    check_failed_extension()
    count = 0
    for modulus in (123, 1023, 2019):
        assert modulus % 3 == 0 and gcd(modulus, 10) == 1
        for layer in (0, 1):
            root = (0, 0, layer)
            for grid in (False, True):
                other = ((1, 10)[layer], 0, layer) if grid else (0, 0, 1 - layer)
                c1, first = make_bank(root, -1, grid, modulus)
                c2, second = make_bank(other, 1, grid, modulus)
                assert first.isdisjoint(second)
                assert {(u, v) for u in first for v in neighbors(u, modulus) & second} == {(root, other)}
                check_punctured_bank(root, other, c1, first, modulus)
                check_punctured_bank(other, root, c2, second, modulus)
                check_complement(first, modulus)
                check_complement(second, modulus)
                count += 2
    print(f"{count} positive punctured-bank tensors and connected complements; "
          f"18 quotient divergences; {check_defects()} positive defect violations.")


if __name__ == "__main__":
    run()

"""Check the four-coordinate transfer and its simple quintic physical obstruction."""

from collections import Counter, deque
from itertools import combinations, product

SIGNS = (-1, 1)
FIELD = (-1, 0, 1)
N = ((0, 1, 1, 1), (-1, 0, 1, -1), (-1, -1, 0, 1), (-1, 1, -1, 0))


def residue(value):
    return (value + 1) % 3 - 1


def add(a, b):
    return tuple(residue(x + y) for x, y in zip(a, b))


def projection(coeffs):
    return tuple(residue(sum(c * x for c, x in zip(coeffs, row))) for row in N)


def check_mark_transfer():
    plane = {projection(c) for c in product(FIELD, repeat=4)}
    assert len(plane) == 9
    assert all(v.count(0) == 1 for v in plane if any(v))
    for w in product(FIELD, repeat=4):
        corrections = {v for v in plane if all(add(v, w))}
        if w in plane:
            assert not corrections
            continue
        near, = (v for v in plane if sum(a != b for a, b in zip(v, w)) == 1)
        j, = (i for i in range(4) if near[i] != w[i])
        assert corrections == {tuple(residue(s * row[j] - p) for row, p in zip(N, near))
                               for s in SIGNS}
    for i in range(4):
        choices = [SIGNS] * 4
        choices[i] = (0,)
        corrections = {projection(c) for c in product(*choices)}
        assert corrections == {v for v in plane if not any(v) or v[i] != 0}
        for w in product(FIELD, repeat=4):
            if not w[i]:
                assert any(all(add(w, v)) for v in corrections) == (w not in plane)


def build_regions():
    # M, Q, J occupy three consecutive blocks of eight vertex labels.
    marks = [(2 * j, 2 * j + 1) for j in range(4)]
    regions = [{} for _ in range(4)]

    def record(i, a, b, value):
        edge = (min(a, b), max(a, b))
        assert a != b and edge not in regions[i]
        regions[i][edge] = value if a < b else -value

    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            record(i, *marks[j], N[j][i])
            for s in range(2):
                tip = 2 * j + s
                side = s if N[j][i] == 1 else 1 - s
                branch = 8 + 2 * i + side
                old = 1 if side == 0 else -1
                if i != (j + 1) % 4:
                    record(i, branch, tip, old)
                    continue
                joint = 16 + 2 * j + s
                k = (j + 2) % 4
                other_side = 1 - s if N[j][k] == 1 else s
                via = (8 + 2 * k + other_side, 16 + 2 * ((j + 1) % 4) + s)
                record(i, branch, joint, old)
                for vertex in via:
                    record(i, joint, vertex, -old)
                    record(i, vertex, tip, -old)
    return marks, regions


def flow_at_sites(row):
    imbalance = Counter()
    for (a, b), value in row.items():
        imbalance[a] += value
        imbalance[b] -= value
    return all(x % 3 == 0 for x in imbalance.values())


def rooted_cut(edges, target):
    residual = [Counter() for _ in range(24)]
    for a, b in edges:
        residual[a][b] += 1
        residual[b][a] += 1
    value = 0
    while True:
        parent = {0: -1}
        queue = deque([0])
        while queue and target not in parent:
            a = queue.popleft()
            for b, capacity in residual[a].items():
                if capacity and b not in parent:
                    parent[b] = a
                    queue.append(b)
        if target not in parent:
            return value
        b = target
        while b:
            a = parent[b]
            residual[a][b] -= 1
            residual[b][a] += 1
            b = a
        value += 1


def all_flows(edges):
    neighbors = {}
    for a, b in edges:
        neighbors.setdefault(a, []).append(b)
        neighbors.setdefault(b, []).append(a)
    root = min(neighbors)
    parent = {root: None}
    order = [root]
    for a in order:
        for b in neighbors[a]:
            if b not in parent:
                parent[b] = a
                order.append(b)
    assert len(parent) == len(neighbors)
    tree = [(min(b, parent[b]), max(b, parent[b])) for b in order[1:]]
    chords = sorted(set(edges) - set(tree))
    for values in product(FIELD, repeat=len(chords)):
        row = dict(zip(chords, values))
        imbalance = Counter()
        for (a, b), v in row.items():
            imbalance[a] += v
            imbalance[b] -= v
        for b, edge in reversed(list(zip(order[1:], tree))):
            row[edge] = residue(-imbalance[b] if edge[0] == b else imbalance[b])
            imbalance[parent[b]] += imbalance[b]
        assert flow_at_sites(row)
        yield row


def check_example():
    marks, regions = build_regions()
    multiplicity = Counter(edge for region in regions for edge in region)
    edges = sorted(multiplicity)
    assert len(edges) == 60
    assert all(multiplicity[e] == (3 if e in marks else 1) for e in edges)
    assert set(Counter(v for e in edges for v in e).values()) == {5}
    assert all(rooted_cut(edges, t) == 5 for t in range(1, 24))
    full = '---+-------+--++-+++-+++---+-----+--+--+-+---++-+--++++--++-'
    assert len(full) == len(edges)
    assert flow_at_sites(dict(zip(edges, (1 if c == '+' else -1 for c in full))))
    exterior = set(edges) - set(marks)
    for first, second in combinations(regions, 2):
        for e, f in product(first.keys() - set(marks), second.keys() - set(marks)):
            seen = {0}
            residual = exterior - {e, f}
            for _ in range(24):
                for a, b in residual:
                    if a in seen or b in seen:
                        seen.update((a, b))
            assert len(seen) == 24
    for i, region in enumerate(regions):
        assert flow_at_sites(region)
        got = set()
        for row in all_flows(region):
            if all(row[e] for e in region if e not in marks):
                got.add(tuple(row.get(e, 0) for e in marks))
        assert got == {tuple(s * r[i] for r in N) for s in SIGNS}
    for switches in product(SIGNS, repeat=4):
        row = {e: residue(sum(s * region.get(e, 0) for s, region in zip(switches, regions)))
               for e in edges}
        assert flow_at_sites(row)
        zeros = [e for e in edges if row[e] == 0]
        assert len(zeros) == 1 and zeros[0] in marks


if __name__ == "__main__":
    check_mark_transfer()
    check_example()
    print("81 marked words and 108 independent three-mark responses checked")
    print("24 vertices, 60 edges, all 23 rooted mincuts equal five")
    print("A full three-flow, four rigid regional responses, and all 16 private superpositions checked")

"""Finite checks of the signed label-count and orientation arguments."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product


def projective():
    # X^5 - 2 is irreducible over F_11. The fifth roots of unity are in
    # the base field and 2 is not a fifth power, so Frobenius cycles the roots.
    q = 11
    modulus = sum(q**i for i in range(5))
    identity = (1, 0, 0, 0, 0)

    def normalize(vector):
        scale = pow(next(x for x in vector if x % q), -1, q)
        return tuple(x * scale % q for x in vector)

    def step(v):  # Multiply by X+1.
        return normalize((v[0] + 2*v[4],) + tuple(v[i] + v[i-1] for i in range(1, 5)))

    logs = {}
    v = identity
    while v not in logs:
        logs[v] = len(logs)
        v = step(v)
    assert v == identity and len(logs) == modulus
    labels = [logs[normalize((a, 1, 0, 0, 0))] for a in range(q)] + [0]
    sums = [sum(a) % modulus for a in combinations_with_replacement(labels, 4)]
    assert len(set(sums)) == len(sums) == 1365
    short = {(x-y) % modulus for x, y in product(labels, repeat=2)}
    signed = defaultdict(set)
    counts = Counter()
    for x in combinations(labels, 3):
        for y in combinations([v for v in labels if v not in x], 3):
            g = (sum(x) - sum(y)) % modulus
            assert g not in short
            counts[g] += 1
            for a, b in combinations(x+y, 2):
                key = tuple(sorted(((a, a in x), (b, b in x))))
                assert key not in signed[g]
                signed[g].add(key)
    assert sum(counts.values()) == 18480
    print("four-sums", len(sums), "signed pairs of triples", sum(counts.values()))
    print("nonempty fiber sizes and frequencies", dict(sorted(Counter(counts.values()).items())))


def graph():
    t = 13
    pairs = [((1, 1, 6), (1, 2, 2)), ((1, 5, 2), (1, 5, 3)),
             ((1, 1, 12), (1, 10, 0))]
    anchors = {a for pair in pairs for a in pair}
    extra = (-1, 0, 0)

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y)) % t

    def cross(x, y):
        v = tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3))
        scale = pow(next(a for a in v if a % t), -1, t)
        return tuple(a * scale % t for a in v)

    plane = ([(1, x, y) for x, y in product(range(t), repeat=2)]
             + [(0, 1, x) for x in range(t)] + [(0, 0, 1)])
    vertices = [v for v in plane if dot(v, v)]
    assert len(vertices) == t*t and anchors <= set(vertices)
    assert all(dot(x, y) for x, y in combinations(anchors, 2))
    assert all(not dot(cross(x, y), cross(x, y)) for x, y in pairs)
    base = {tuple(sorted((x, y, cross(x, y))))
            for x, y in combinations(vertices, 2) if not dot(x, y)}
    triangles = base | {(extra, a, b) for a, b in pairs}
    vertices.append(extra)
    edges, neighbors = {}, defaultdict(set)
    for triangle in triangles:
        a, b, c = triangle
        for x, y in ((a, b), (b, c), (c, a)):
            assert (x, y) not in edges
            edges[x, y] = triangle, 1
            edges[y, x] = triangle, 0
            neighbors[x].add(y)
            neighbors[y].add(x)
    assert all(len(neighbors[x] & neighbors[y]) == 1 for x, y in edges)
    cycles = set()
    for a, c in combinations(sorted(vertices), 2):
        for b, d in combinations(neighbors[a] & neighbors[c], 2):
            if a == min(a, b, c, d):
                cycles.add((a, b, c, d))

    def data(cycle):
        return [edges[x, y] for x, y in zip(cycle, cycle[1:] + cycle[:1])]

    stars = {T for T in base if anchors.intersection(T)}
    linked, assigned, flips = set(), set(), set()
    for cycle in sorted(cycles, key=lambda C: extra not in C):
        bits = data(cycle)
        if extra in cycle:
            choices = {T for T, _ in bits if T in stars}
            assert len(choices) == 2 and not choices.intersection(linked)
            linked.update(choices)
        else:
            choices = {T for T, _ in bits if T in base - stars}
            assert len(choices) == 1 and not choices.intersection(assigned)
            assigned.update(choices)
        if sum(bit ^ (T in flips) for T, bit in bits) % 2 == 0:
            flips.add(min(choices))
    for cycle in cycles:
        assert sum(bit ^ (T in flips) for T, bit in data(cycle)) % 2 == 1
    assert (len(base), len(cycles), len(linked), len(assigned)) == (364, 40, 14, 33)
    print("base triangles", len(base), "four-cycles", len(cycles),
          "linked stars", len(linked), "interior assignments", len(assigned))


if __name__ == "__main__":
    projective()
    graph()

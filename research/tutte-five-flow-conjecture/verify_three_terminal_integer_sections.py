"""Check three-port integer sections, their singular polygons and six repair tests."""

from collections import defaultdict
from itertools import permutations, product


CHANGES = ((0, -1, 1), (1, 0, -1), (-2, 0, 2), (0, 2, -2),
           (-3, 2, 1), (-2, 3, -1))


def points(low, high, total):
    return {(a, b, total - a - b)
            for a in range(low[0], high[0] + 1)
            for b in range(low[1], high[1] + 1)
            if low[2] <= total - a - b <= high[2]}


def verify_boxes():
    count = singular = 0
    largest = 0
    for x, y in product(range(5), repeat=2):
        for widths in product(range(6), repeat=3):
            for slack in range(sum(widths) + 1):
                low = (x, y, -x - y - slack)
                high = tuple(a + w for a, w in zip(low, widths))
                box = points(low, high, 0)
                count += 1
                if any(all(q % 5 for q in row) for row in box):
                    continue
                singular += 1
                fixed = [next(iter(vals)) for vals in map(set, zip(*box)) if len(vals) == 1]
                if fixed:
                    assert len(box) <= 2 or any(a % 5 == 0 for a in fixed)
                    continue
                centers = [row for row in box if all(q % 5 == 0 for q in row)]
                assert len(centers) == 1
                center = centers[0]
                assert all(max(abs(q - c) for q, c in zip(row, center)) <= 1 for row in box)
                largest = max(largest, len(box))
    assert largest == 7
    return count, singular, largest


def terminal_bounds(vertices, native, values, ports):
    upper = [3 * len(native)] * 3
    lower = upper.copy()
    for mask in range(1 << len(vertices)):
        bank = {v for i, v in enumerate(vertices) if mask >> i & 1}
        trace = [i for i, v in enumerate(ports) if v in bank]
        if len(trace) not in (1, 2):
            continue
        cap = sum(4 - val for (u, v), val in zip(native, values) if u in bank and v not in bank)
        cap += sum(val - 1 for (u, v), val in zip(native, values) if u not in bank and v in bank)
        if len(trace) == 1:
            i = trace[0]
            upper[i] = min(upper[i], cap)
        else:
            i = 3 - sum(trace)
            lower[i] = min(lower[i], cap)
    return lower, upper


def verify_physical(n, edges):
    """Obtain boundary sections once by enumeration and independently by all cuts."""
    ports = [v if u == 0 else u for u, v in edges if 0 in (u, v)]
    internal = [v for v in range(1, n) if v not in ports]
    native = [(u, v) for u, v in edges if 0 not in (u, v)]
    boundaries = defaultdict(set)
    seeds = {}
    for values in product(range(1, 5), repeat=len(native)):
        div = [0] * n
        for (u, v), val in zip(native, values):
            div[u] += val
            div[v] -= val
        sector = tuple(div[v] for v in internal)
        if any(d % 5 for d in sector):
            continue
        word = tuple(div[v] for v in ports)
        boundaries[sector].add(word)
        seeds[sector] = (values, word)

    private = 0
    for sector, words in boundaries.items():
        values, seed = seeds[sector]
        lower, upper = terminal_bounds(range(1, n), native, values, ports)
        low = [a - l for a, l in zip(seed, lower)]
        high = [a + h for a, h in zip(seed, upper)]
        assert points(low, high, sum(seed)) == words
        full = any(all(q % 5 for q in word) for word in words)
        for order in permutations(range(3)):
            ordered = {tuple(word[i] for i in order) for word in words}
            for word in ordered:
                if tuple(q % 5 for q in word) != (1, 4, 0):
                    continue
                private += 1
                assert full == any(tuple(q + d for q, d in zip(word, change)) in ordered
                                   for change in CHANGES)
    return len(boundaries), private


def verify_seven_word_graph():
    arcs = []
    ports = (4, 9, 14)
    for i in range(3):
        p, d, negative_p, negative_d, port = range(5 * i, 5 * i + 5)
        arcs.extend(((d, p, 2), (negative_p, negative_d, 2), (d, negative_d, 2),
                     (p, port, 1), (port, negative_p, 1),
                     (p, 5 * ((i + 1) % 3) + 2, 1), (d, 5 * ((i - 1) % 3) + 3, 1)))
    edges = [(u, v) for u, v, _ in arcs]
    values = [q for _, _, q in arcs]
    divergences = [0] * 15
    for u, v, q in arcs:
        divergences[u] += q
        divergences[v] -= q
    assert all(d % 5 == 0 for d in divergences)
    assert all(divergences[v] == 0 for v in ports)
    lower, upper = terminal_bounds(range(15), edges, values, ports)
    assert lower == upper == [1, 1, 1]
    cycle = [15, 4, 0, 1, 13, 11, 10, 2, 3, 6, 8, 7, 9, 5, 12, 14]
    closed = {frozenset(edge) for edge in edges + [(15, v) for v in ports]}
    assert set(cycle) == set(range(16))
    assert all(frozenset(pair) in closed for pair in zip(cycle, cycle[1:] + cycle[:1]))
    return len(points([-1] * 3, upper, 0))


if __name__ == "__main__":
    print("Hamiltonian graph, sharp physical section size:", verify_seven_word_graph())
    print("Boxes, singular boxes, largest singular polygon:", verify_boxes())
    cube = [(v, v ^ (1 << i)) for v in range(8) for i in range(3) if not (v >> i) & 1]
    mobius = [(v, (v + 1) % 8) for v in range(8)] + [(v, v + 4) for v in range(4)]
    for name, edges in (("cube", cube), ("Wagner graph", mobius)):
        print(name, "(physical sections, ordered private words):", verify_physical(8, edges))

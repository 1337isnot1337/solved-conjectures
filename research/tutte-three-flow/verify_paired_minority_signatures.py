"""Exact two-copy minority support, affine flats, cover flows, and cut checks."""

from collections import Counter
from itertools import combinations, product


def adjacency(order, edges):
    adj = [[] for _ in range(order)]
    for i, (v, w) in enumerate(edges):
        adj[v].append((i, w))
        adj[w].append((i, v))
    return adj


def components(adj):
    unseen = set(range(len(adj)))
    result = []
    while unseen:
        sites = [unseen.pop()]
        for v in sites:
            for _, w in adj[v]:
                if w in unseen:
                    unseen.remove(w)
                    sites.append(w)
        result.append(sites)
    return result


def split_graph(edges, parts):
    n = len(parts)
    second = {}
    for v, selected in enumerate(parts):
        if selected:
            second[v] = n + len(second)
    split = [tuple(second[v] if i in parts[v] else v for v in e)
             for i, e in enumerate(edges)]
    return split, adjacency(n + len(second), split)


def balanced_pairs(n, edges, forbidden, target):
    parts = [{i} if i is not None else set() for i in forbidden]
    split, adj = split_graph(edges, parts)
    bits = {}
    for sites in components(adj):
        odd = [v for v in sites if len(adj[v]) % 2]
        hub = len(adj)
        start = hub if odd else sites[0]
        work = {v: adj[v].copy() for v in sites}
        work[hub] = []
        for i, v in enumerate(odd, len(edges)):
            work[hub].append((i, v))
            work[v].append((i, hub))
        stack = [(start, None)]
        used, circuit = set(), []
        while stack:
            v, incoming = stack[-1]
            if not work[v]:
                stack.pop()
                if incoming is not None:
                    circuit.append((incoming, v))
                continue
            i, w = work[v].pop()
            if i not in used:
                used.add(i)
                stack.append((w, i))
        bit = 0
        previous = start
        for i, v in reversed(circuit):
            if i < len(edges):
                bits[i, previous] = bit
                bits[i, v] = bit ^ (target >> i & 1)
                bit = bits[i, v] ^ 1
            else:
                bit = 0
            previous = v
        if not odd and bit:
            return None
    pairs = []
    for v, row in enumerate(adjacency(n, edges)):
        signs = []
        for i, _ in row:
            side = edges[i].index(v)
            signs.append(bits[i, split[i][side]])
        minority = int(sum(signs) == 2)
        pair = tuple(i for (i, _), s in zip(row, signs) if s == minority)
        assert len(pair) == 2 and forbidden[v] not in pair
        pairs.append(pair)
    return pairs


def signature(choice, full, canonical):
    value = full
    for i in choice:
        value ^= 1 << i
    return canonical[value]


def cover_edges(edges, voltages, sheets):
    return [(sheets * v + s, sheets * w + (s ^ voltage))
            for (v, w), voltage in zip(edges, voltages) for s in range(sheets)]


def verify_flows(n, edges, choices, fields, cuts):
    # Give each layer its own deck coordinate; verify both on literal lifted edges.
    voltages = [(fields[0] >> i & 1) | ((fields[1] >> i & 1) << 1)
                for i in range(len(edges))]
    lift = cover_edges(edges, voltages, 4)
    assert len(components(adjacency(4 * n, lift))) == 1
    for layer, (choice, field) in enumerate(zip(choices, fields)):
        raw = sum(1 << i for i in range(len(edges)))
        for i in choice:
            raw ^= 1 << i
        switches = cuts[raw ^ field]
        divergence = [0] * (4 * n)
        for idx, (a, b) in enumerate(lift):
            i = idx // 4
            u, v = edges[i]
            bit_u = (switches >> u & 1) ^ (choice[u] == i) ^ (a >> layer & 1)
            bit_v = (switches >> v & 1) ^ (choice[v] == i) ^ (b >> layer & 1)
            assert bit_u != bit_v
            divergence[a] += (-1) ** bit_u
            divergence[b] += (-1) ** bit_v
        assert all(abs(d) == 3 for d in divergence)


def support_tests(n, edges, forbidden_lists):
    m = len(edges)
    full = (1 << m) - 1
    adj = adjacency(n, edges)
    cuts = {sum(1 << i for i, (a, b) in enumerate(edges) if (s >> a ^ s >> b) & 1): s
            for s in range(1 << (n - 1))}
    canonical = [None] * (1 << m)
    for value in range(1 << m):
        if canonical[value] is None:
            for cut in cuts:
                canonical[value ^ cut] = value
    targets = set(canonical)
    test_count = flat_count = cover_count = 0
    for forbidden in forbidden_lists:
        choices = [[i for i, _ in row if i != f] for f, row in zip(forbidden, adj)]
        support = {signature(z, full, canonical) for z in product(*choices)}
        # Minimum binary coset representatives coincide with zeroing fixed pivot bits.
        sums = {x ^ y for x in support for y in support}
        assert sums <= targets
        _, split_adj = split_graph(edges, [{i} if i is not None else set() for i in forbidden])
        closed = [sum(1 << i for i in {e for v in comp for e, _ in split_adj[v]})
                  for comp in components(split_adj) if all(len(split_adj[v]) == 4 for v in comp)]
        for target in sorted(targets):
            pairs = balanced_pairs(n, edges, forbidden, target)
            expected = all((cycle & target).bit_count() % 2 == 0 for cycle in closed)
            assert (target in sums) == expected == (pairs is not None)
            test_count += 1
            if pairs is None:
                continue
            a, b = zip(*pairs)
            left = signature(a, full, canonical)
            right = signature(b, full, canonical)
            assert left ^ right == target
            _, pair_adj = split_graph(edges, pairs)
            flat = {signature(z, full, canonical) for z in product(*pairs)}
            assert len(flat) == 1 << (n + 1 - len(components(pair_adj)))
            assert flat <= support and all(t ^ target in support for t in flat)
            flat_count += 1
            if left and right and target and cover_count < 100:
                verify_flows(n, edges, (a, b), (left, right), cuts)
                cover_count += 1
    return test_count, flat_count, cover_count


def verify_cover_cuts():
    # Reduce voltages on the first (tree) edge to zero. Enumerate all ranks two
    # and one on the quintic dipole, and sample full-rank rank-three covers.
    base = [(0, 1)] * 5
    totals = []
    for k in (1, 2, 3):
        q = 1 << k
        count = 0
        for other in product(range(q), repeat=4):
            lift = cover_edges(base, (0,) + other, q)
            if len(components(adjacency(2 * q, lift))) != 1:
                continue
            minimum = 5
            for s in range(1, 1 << (2 * q - 1)):
                width = sum((s >> a ^ s >> b) & 1 for a, b in lift)
                minimum = min(minimum, width)
            assert minimum >= min(5, 2 * k)
            count += 1
            if k == 3 and count == 4:
                break
        totals.append(count)
    return totals


def projection_tests():
    """Test physical cycle localization against independent switches and all minority rows."""
    n = 6
    edges = list(combinations(range(n), 2))
    rows = [[i for i, _ in row] for row in adjacency(n, edges)]
    triangles = []
    for a, b in combinations(range(1, n), 2):
        triangles.append(sum(1 << edges.index(e) for e in ((0, a), (0, b), (a, b))))
    tests = [list(group) for size in (1, 2) for group in combinations(triangles, size)]
    tests += [triangles[:4], triangles[::2], triangles[:6], triangles[-6:]]
    # The six independent triangles inside K5 violate the rank test on five sites.
    tests.append([t for t in triangles if not any(t >> i & 1 for i in rows[5])])
    failing = 0
    for basis in tests:
        h = len(basis)
        even = {0}
        for t in basis:
            even |= {z ^ t for z in even}
        assert len(even) == 1 << h
        feasible = True
        for X in range(1 << n):
            inside = sum(1 << i for i, (u, v) in enumerate(edges)
                         if X >> u & 1 and X >> v & 1)
            if sum(z & ~inside == 0 for z in even) > 1 << X.bit_count():
                feasible = False
                break
        evaluation = [sum((t >> i & 1) << j for j, t in enumerate(basis))
                      for i in range(len(edges))]
        choices = [{evaluation[i] ^ evaluation[j] for i, j in combinations(row, 2)}
                   for row in rows]

        def independent(start, span):
            if len(span) == 1 << h:
                return True
            if start == n or len(span) << (n - start) < 1 << h:
                return False
            return any(independent(start + 1, span | {z ^ t for z in span})
                       for t in choices[start] if t not in span) or independent(start + 1, span)

        assert feasible == independent(0, {0})
        counts = Counter()
        offset = sum((t.bit_count() % 2) << j for j, t in enumerate(basis))
        for picked in product(*rows):
            signature_bits = offset
            for i in picked:
                signature_bits ^= evaluation[i]
            counts[signature_bits] += 1
        if feasible:
            assert len(counts) == 1 << h and min(counts.values()) >= 5 ** (n - h)
        else:
            failing += 1
    assert failing >= 1
    return len(tests), failing


def main():
    dipole = [(0, 1)] * 5
    dipole_lists = list(product((None, 0, 1, 2, 3, 4), repeat=2))
    complete = list(combinations(range(6), 2))
    ring = [complete.index(tuple(sorted((v, (v + 1) % 6)))) for v in range(6)]
    matching = [complete.index(tuple(sorted((v, v ^ 1)))) for v in range(6)]
    lists = [[None] * 6, matching, ring, [x if v % 2 else None for v, x in enumerate(ring)]]
    cases = [support_tests(2, dipole, dipole_lists), support_tests(6, complete, lists)]
    print("Signature targets, affine flats, literal connected four-sheet flow pairs:", cases)
    print("Predetermined cover tests, failed independent-switch conditions:", projection_tests())
    print("Connected dipole covers checked by all cuts at deck ranks 1, 2, 3:", verify_cover_cuts())


if __name__ == "__main__":
    main()

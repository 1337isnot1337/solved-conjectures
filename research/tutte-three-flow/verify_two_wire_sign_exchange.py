"""Verify common socket pairs and simple four-connected blocked exchanges."""

from collections import Counter, defaultdict, deque
from itertools import combinations

from verify_cut_switch_distance import incidence_data, socket_rows


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            break
        sub = (sub - 1) & mask


def orientation_rows(edges, n, sectors):
    """Enumerate actual ternary unit orientations by their local signs."""
    incident = incidence_data(edges, n)
    rows = defaultdict(list)
    for positive in sectors:
        choices = socket_rows(incident, [4 if positive >> v & 1 else 1 for v in range(n)])

        def visit(v, occupied, chosen):
            if v == n:
                rows[positive].append(tuple(chosen))
                return
            for mask in choices[v]:
                if not mask & occupied:
                    visit(v + 1, occupied | mask, [*chosen, mask])

        visit(0, 0, [])
    return rows


def check_small(edges, n, seeds=None):
    full = (1 << n) - 1
    if seeds is None:
        seeds = [sum(1 << v for v in sites) for sites in combinations(range(n), n // 2)]
    targets = {pos ^ (1 << x) ^ (1 << y) for pos in seeds
               for x in bits(pos) for y in bits(full ^ pos)}
    flows = orientation_rows(edges, n, targets)
    ecount = [
        sum(bool(s >> u & s >> v & 1) for u, v in edges) for s in range(full + 1)
    ]
    counts = Counter()
    for pos in seeds:
        d = [ecount[s] - (s & pos).bit_count() - 4 * (s & ~pos).bit_count()
             for s in range(full + 1)]
        if max(d) != 1:
            continue
        counts['sectors'] += 1
        maximizers = [s for s, value in enumerate(d) if value == 1]
        if any(a & ~b and b & ~a for a, b in combinations(maximizers, 2)):
            counts['crossing sectors'] += 1
        left = right = full
        for s in maximizers:
            left &= s
            right &= full ^ s
        for s in maximizers:
            cut = {i for i, (u, v) in enumerate(edges) if ((s >> u) ^ (s >> v)) & 1}
            sides = []
            loops = []
            for shore, roots, deficit in ((s, left & pos, d),
                                          (full ^ s, right & ~pos, list(reversed(d)))):
                owner = {i: next(v for v in edges[i] if shore >> v & 1) for i in cut}
                graph, eligible = {}, {}
                for x in bits(roots):
                    allowed_sets = list(subsets(shore & ~(1 << x)))
                    tight_union = 0
                    for t in allowed_sets:
                        if deficit[t] == 0:
                            tight_union |= t
                    assert deficit[tight_union] == 0
                    eligible[x] = {i for i in cut if not tight_union >> owner[i] & 1}
                    pairs = set()
                    for p, q in combinations(sorted(cut), 2):
                        if all(deficit[t] + ((t >> owner[p]) & 1) + ((t >> owner[q]) & 1) <= 0
                               for t in allowed_sets):
                            pairs.add((p, q))
                    available = shore & ~(tight_union | (1 << x))
                    one_sets = [t for t in subsets(available) if t and deficit[t | tight_union] == -1]
                    blocks = [t for t in one_sets if not any(t != u and not t & ~u for u in one_sets)]
                    for block, other in combinations(blocks, 2):
                        assert not block & other
                        assert not any((block >> a & other >> b & 1) or (block >> b & other >> a & 1)
                                       for a, b in edges)
                    for p, q in combinations(sorted(eligible[x]), 2):
                        joined = any(block >> owner[p] & block >> owner[q] & 1 for block in blocks)
                        assert ((p, q) in pairs) == (not joined)
                        counts['parallel tests'] += 1
                    graph[x] = pairs
                sides.append(graph)
                loops.append(eligible)
            for x, left_pairs in sides[0].items():
                for y, right_pairs in sides[1].items():
                    pairs = left_pairs & right_pairs
                    post = pos ^ (1 << x) ^ (1 << y)
                    direct = set()
                    for row in flows[post]:
                        out = 0
                        for v in bits(s):
                            out |= row[v]
                        incoming = tuple(i for i in sorted(cut) if not (out >> i & 1))
                        assert len(incoming) == 2
                        direct.add(incoming)
                    assert pairs == direct
                    active = loops[0][x] & loops[1][y]
                    active_pairs = set(combinations(sorted(active), 2))
                    assert bool(pairs) == bool(active_pairs & left_pairs and active_pairs & right_pairs)
                    xy = [i for i in cut if set(edges[i]) == {x, y}]
                    if xy:
                        assert bool(pairs) == (len(active) >= 2)
                        counts['tight covers'] += not pairs
                    counts['root pairs'] += 1
                    counts['common wire pairs'] += len(pairs)
    return counts


def blocked_host(m):
    s = 3 * m - 1
    bank = 2 * m + 2 * s
    edges = []
    for side in (0, bank):
        for base in (0, m):
            edges.extend((side + base + j, side + base + (j + 1) % m) for j in range(m))
        path = [side, *range(side + 2 * m, side + bank), side + m]
        edges.extend(zip(path, path[1:]))
    color = []
    for copy in (0, 1):
        color.extend((j % 2) ^ copy for j in range(m))
        color.extend((1 - j % 2) ^ copy for j in range(m))
        color.extend((1 - i % 2) ^ copy for i in range(2 * s))
    for side, opposite in ((0, bank), (bank, 0)):
        for parity in (0, 1):
            lobes = [side + j for j in range(2 * m) if color[side + j] == parity
                     for _ in range(2 if j in (0, m) else 3)]
            rail = [opposite + 2 * m + i for i in range(2 * s)
                    if color[opposite + 2 * m + i] != parity]
            # Give the two ends of the opposite rail sockets from its first lobe.
            rail.sort(key=lambda v: v not in (opposite + 2 * m, opposite + bank - 1))
            assert len(lobes) == len(rail) == s and lobes[0] < side + m
            edges.extend(zip(lobes, rail))
    for i in range(2 * s):
        edges.extend((2 * m + i, bank + 2 * m + (i + shift) % (2 * s)) for shift in (0, 2))
    n = 2 * bank
    assert len(set(tuple(sorted(edge)) for edge in edges)) == len(edges)
    assert all(mask.bit_count() == 5 for mask in incidence_data(edges, n))
    assert all(color[u] != color[v] for u, v in edges)
    return edges, color, bank


def orientable(edges, weights):
    """Assign each physical edge a tail using augmenting paths through full owners."""
    owned = [set() for _ in weights]
    for i, ends in enumerate(edges):
        back = {v: None for v in ends}
        queue = deque(ends)
        while queue:
            v = queue.popleft()
            if len(owned[v]) < weights[v]:
                break
            for j in owned[v]:
                a, b = edges[j]
                w = b if a == v else a
                if w not in back:
                    back[w] = (v, j)
                    queue.append(w)
        else:
            return False
        while back[v] is not None:
            previous, token = back[v]
            owned[previous].remove(token)
            owned[v].add(token)
            v = previous
        owned[v].add(i)
    return True


def four_connected(edges, n):
    neighbors = [dict() for _ in range(n)]
    for u, v in edges:
        neighbors[u][v] = neighbors[v][u] = 1
    for target in range(1, n):
        residual = [adj.copy() for adj in neighbors]
        for _ in range(4):
            back = {0: None}
            queue = deque([0])
            while queue and target not in back:
                v = queue.popleft()
                for w, cap in residual[v].items():
                    if cap and w not in back:
                        back[w] = v
                        queue.append(w)
            if target not in back:
                return False
            v = target
            while v:
                u = back[v]
                residual[u][v] -= 1
                residual[v][u] += 1
                v = u
    return True


def main():
    stats = Counter()
    n = 8
    for cycle_lengths in ([8], [4, 4], [3, 5]):
        missing = set()
        first = 0
        for length in cycle_lengths:
            for i in range(length):
                missing.add(tuple(sorted((first + i, first + (i + 1) % length))))
            first += length
        stats.update(check_small([e for e in combinations(range(n), 2) if e not in missing], n))
    n = 12
    edges = [(i, j) for i, j in combinations(range(n), 2) if min(j - i, n + i - j) in (1, 2, 6)]
    stats.update(check_small(edges, n, seeds=[sum(1 << i for i in (0, 1, 2, 3, 5, 8))]))
    assert stats['common wire pairs'] and stats['tight covers'] and stats['crossing sectors']
    print(dict(stats))
    tested = 0
    for m in (4, 6, 8):
        edges, color, bank = blocked_host(m)
        assert four_connected(edges, 2 * bank)
        assert orientable(edges, [4 if c else 1 for c in color])
        for x in range(bank):
            for y in range(bank, 2 * bank):
                weights = [4] * bank + [1] * bank
                weights[x], weights[y] = 1, 4
                assert not orientable(edges, weights)
                tested += 1
        print(f"two {m}-cycle lobes per bank: {2 * bank} vertices, {bank**2} blocked sign exchanges")
    print(f"{tested} blocked exchanges tested by full physical tail assignments")


if __name__ == '__main__':
    main()

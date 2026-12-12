"""Check fixed-sector repair criteria, residual cubes and compatible path flows."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product

from verify_original_circular_puncture import (
    Network, bounded, divergence, modular_flows, physical_cuts, signed_edges,
)


def sector(n, edges, f):
    signed = signed_edges(edges, f)
    p, q = [[edge for edge, x in zip(signed, f) if abs(x) == value]
            for value in (2, 3)]
    a, b = [divergence(n, arcs, [1] * len(arcs)) for arcs in (p, q)]
    beta = tuple((3 * x + y) // 7 for x, y in zip(a, b))
    gamma = tuple((x - 2 * y) // 7 for x, y in zip(a, b))
    assert all(x == 2 * z + g and y == z - 3 * g
               for x, y, z, g in zip(a, b, beta, gamma))
    passing_p = bounded(n, p, [2 * g for g in gamma], 0, 1) is not None
    passing_q = bounded(n, q, [-g for g in gamma], 0, 1) is not None
    return beta, passing_p, passing_q


def t_cycles(n, arcs):
    """Simple directed cycles on distinct physical edges, including parallel digons."""
    adjacency = [[] for _ in range(n)]
    for u, v, i, sign in arcs:
        adjacency[u].append((v, i, sign))

    def extend(start, u, seen, used, path):
        for v, i, sign in adjacency[u]:
            if i in used:
                continue
            step = (i, sign)
            if v == start:
                yield (*path, step)
            elif v > start and v not in seen:
                yield from extend(start, v, seen | {v}, used | {i}, (*path, step))

    for u in range(n):
        yield from extend(u, u, {u}, set(), ())


def check_cube(n, edges, beta, rows, counts):
    reference = divergence(n, edges, [1] * len(edges))
    flips = bounded(n, edges, [(v - b) // 2 for v, b in zip(reference, beta)], 0, 1)
    dsign = [1 - 2 * x for x in flips]
    directed = signed_edges(edges, dsign)
    points = {tuple((x * d) % 7 for x, d in zip(row, dsign)) for row in rows}
    y = min(points)  # the lexicographic minimum is a vertex
    residual = []
    for i, ((u, v), x) in enumerate(zip(directed, y)):
        if x < 5:
            residual.append((u, v, i, 1))
        if x > 2:
            residual.append((v, u, i, -1))
    cycles = list(t_cycles(n, residual))
    used, selected, marks = set(), [], []
    for cycle in sorted(cycles, key=len):
        if not used.isdisjoint(cycle):
            continue
        private = next(i for i, _ in cycle if y[i] in (2, 5))
        marks.append(private)
        selected.append(cycle)
        used.update(cycle)
        if len(selected) == 5:
            break
    assert len(set(marks)) == len(marks)
    for switches in product((False, True), repeat=len(selected)):
        changed = list(y)
        for flag, cycle in zip(switches, selected):
            if flag:
                for i, sign in cycle:
                    changed[i] += sign
        assert tuple(changed) in points
        assert [changed[i] in (3, 4) for i in marks] == list(switches)
        counts['cube states'] += 1
    counts['largest cube'] = max(counts['largest cube'], len(selected))


def integer_sectors(n, edges):
    """Independent integer cotree test with the forbidden magnitude three."""
    adjacent = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adjacent[u].append((v, i))
        adjacent[v].append((u, i))
    order, seen, tree = [0], {0}, []
    for u in order:
        for v, i in adjacent[u]:
            if v not in seen:
                seen.add(v)
                order.append(v)
                tree.append((v, u, i))
    assert len(seen) == n
    chords = sorted(set(range(len(edges))) - {i for _, _, i in tree})
    possible = {-5, -4, -2, 2, 4, 5}
    answers = set()
    for choice in product(sorted(possible), repeat=len(chords)):
        values = [0] * len(edges)
        for i, x in zip(chords, choice):
            values[i] = x
        debts = list(divergence(n, edges, values))
        for v, u, i in reversed(tree):
            x = debts[v] if edges[i][1] == v else -debts[v]
            if x not in possible:
                break
            values[i] = x
            debts[u] += debts[v]
        else:
            assert not any(divergence(n, edges, values))
            answers.add(divergence(n, edges, [1 if x > 0 else -1 for x in values]))
    return answers


def check_sectors(n, edges, counts):
    rows, passing = defaultdict(list), [set(), set()]
    for flow in modular_flows(n, edges, 7, (-3, -2, 2, 3)):
        beta, p, q = sector(n, edges, flow)
        rows[beta].append(flow)
        for good, family in zip((p, q), passing):
            if good:
                family.add(beta)
        counts['seven-flows'] += 1
    assert passing[0] == integer_sectors(n, edges)
    cuts = physical_cuts(n, edges)
    for beta, flows in rows.items():
        ternary = all(3 * abs(sum(beta[v] for v in s)) <= width for s, width, _ in cuts)
        assert ternary == (beta in passing[1])
        check_cube(n, edges, beta, flows, counts)
    counts['sectors'] += len(rows)


def check_paths(n, graph, i, flow, counts):
    u, v = graph[i]
    h = graph[:i] + graph[i + 1:]
    directed = signed_edges(h, flow)
    bound = len(graph) + 1
    network = Network(n)
    sources = []
    for a, b in directed:
        sources.append((network.arc(a, b, bound), network.arc(b, a, 1)))
    value = network.maximum(v, u)
    beta = [x // 3 for x in divergence(n, directed, [1] * len(h))]
    beta[u] += 1
    beta[v] -= 1
    widths = [c for s, c, bond in physical_cuts(n, graph)
              if bond and 3 * abs(sum(beta[j] for j in s)) > c]
    if value >= bound:
        assert not widths
        return
    assert value + 1 == min(widths)
    capacity = [f[2] - r[2] for f, r in sources]
    paths = []
    for _ in range(value):
        previous, search = {v: None}, deque([v])
        while search and u not in previous:
            a = search.popleft()
            for j, (l, r) in enumerate(directed):
                if capacity[j] < 0:
                    l, r = r, l
                if capacity[j] and l == a and r not in previous:
                    previous[r] = (a, j)
                    search.append(r)
        assert u in previous
        path = [0] * len(h)
        a = u
        while a != v:
            a, j = previous[a]
            path[j] = 1 if capacity[j] > 0 else -1
            capacity[j] -= path[j]
        paths.append(path)
    for j in range(len(h)):
        signs = [path[j] for path in paths]
        assert signs.count(-1) <= 1 and not (min(signs) < 0 < max(signs))
    def verify_change(coeffs):
        currents = [1 + sum(c * path[j] for c, path in zip(coeffs, paths))
                    for j in range(len(h))]
        assert not any(x % 3 for x in divergence(n, directed + [(u, v)], currents + [1]))
        return {j for j, a in enumerate(currents) if a % 3 == 0}
    for k, path in enumerate(paths):
        assert verify_change([int(j == k) for j in range(value)]) == {j for j, x in enumerate(path) if x < 0}
    for size in range(2, value + 1, 3):
        for selected in combinations(range(value), size):
            zeros = verify_change([-int(j in selected) for j in range(value)])
            assert zeros == {j for j in range(len(h)) if sum(paths[k][j] > 0 for k in selected) % 3 == 1}
            counts['path subsets'] += 1
            if zeros:
                counts['nonempty forward obstructions'] += 1
    counts['finite path packings'] += 1


def persistent_sector(counts):
    s, t, z = 0, 1, 2
    ws = list(range(3, 7))
    edges = [(s, w) for w in ws[:3] for _ in range(3)] + [(s, t)] * 5
    edges += [(w, t) for w in ws[:3]] + [(ws[-1], t)] * 5
    edges += [(z, w) for w in ws] + [(z, t)]
    ternary = [1] * 9 + [1, 1, 1, 1, -1] + [1] * 3 + [1, 1, 1, -1, -1] + [1] * 4 + [-1]
    assert not any(x % 3 for x in divergence(7, edges, ternary))
    assert min(width for _, width, _ in physical_cuts(7, edges)) >= 4
    base = [2] * 22 + [3] * 4 + [2]
    beta, p, q = sector(7, edges, base)
    assert (p, q) == (False, False) and beta[s] == -beta[t] == 6
    full_core = []
    for spoke in product((-3, -2, 2, 3), repeat=4):
        row = [2] * 22 + list(spoke) + [2]
        if not any(x % 7 for x in divergence(7, edges, row)):
            full_core.append(row)
    assert full_core == [base]
    def vertex(x, y):
        i = 4 * (x % 4) + y % 4
        return 0 if not i else 6 + i
    squares = []
    for x, y in product(range(4), repeat=2):
        if (x + y) % 2 == 0:
            corners = [vertex(x, y), vertex(x + 1, y), vertex(x + 1, y + 1), vertex(x, y + 1)]
            squares.extend(zip(corners, corners[1:] + corners[:1]))
    assert len({tuple(sorted(e)) for e in squares}) == 32
    for choices in product((2, 3), repeat=8):
        row = base + [a for a in choices for _ in range(4)]
        assert not any(x % 7 for x in divergence(22, edges + squares, row))
        assert sector(22, edges + squares, row) == (beta + (0,) * 15, False, False)
        counts['fixed-sector double failures'] += 1


def check_chain(counts):
    # Two independent three-wire paths between the endpoints give crossing tight cuts.
    links = [(0, 1), (1, 2), (2, 5), (0, 3), (3, 4), (4, 5)]
    edges = [link for link in links for _ in range(3)] + [(0, 5)]
    beta = (3, 0, 0, 0, 0, -3)
    full = set(range(6))
    tight = [s for s, c, _ in physical_cuts(6, edges)
             if 7 * sum(beta[v] for v in s) == 3 * c]
    assert len(tight) == 9
    assert any(a - b and b - a for a in tight for b in tight)
    chain = [set(range(1)), {0, 1}, {0, 1, 3}, {0, 1, 2, 3}, set(range(5))]
    assert all(s in tight for s in chain)
    def crossing(shore):
        return {i for i, (a, b) in enumerate(edges) if (a in shore) != (b in shore)}
    assert set.union(*(crossing(s) for s in tight)) == set.union(*(crossing(s) for s in chain))
    # Direct lift choices on six labeled triples. Conservation fixes their sizes along each path.
    direct = defaultdict(set)
    for a, b in product(range(3), repeat=2):
        if a + b not in (1, 2):
            continue
        choices = [list(combinations(range(3 * j, 3 * j + 3), a if j < 3 else b)) for j in range(6)]
        for groups in product(*choices):
            neg = frozenset().union(*groups, {18} if a + b == 1 else set())
            currents = [-5 if i in neg else 2 for i in range(19)]
            assert not any(divergence(6, edges, currents))
            assert divergence(6, edges, [-1 if i in neg else 1 for i in range(19)]) == beta
            direct[a + b].add(neg)
    # Label one reverse path per wire at each tight cut simultaneously.
    for size in (1, 2):
        for labels in combinations(range(6), size):
            selected = {3 * segment + a % 3 for a in labels
                        for segment in (range(3) if a < 3 else range(3, 6))}
            signed = [-1 if i in selected else 1 for i in range(18)] + [-1 if size == 1 else 1]
            assert not any(z % 3 for z in divergence(6, edges, signed))
            for shore in tight:
                sockets = crossing(shore)
                assert len(selected & sockets) == size
                assert all(signed[i] for i in sockets)
            counts['common routed seam prescriptions'] += 1
    for required in (1, 2):
        states = {frozenset(): {frozenset()}}
        previous = set()
        for shore in chain + [full]:
            incoming = crossing(previous) - {18}
            outgoing = crossing(shore) - {18}
            through = incoming & outgoing
            new = defaultdict(set)
            for chosen in combinations(sorted(outgoing), required if outgoing else 0):
                chosen = frozenset(chosen)
                for old, histories in states.items():
                    if (old & through) != (chosen & through):
                        continue
                    for history in histories:
                        new[chosen].add(history | chosen)
            states, previous = new, shore
        recovered = {neg | ({18} if required == 1 else set()) for neg in states[frozenset()]}
        assert recovered == direct[required]
        counts['chain lifts'] += len(recovered)


def main():
    fixtures = [(2, [(0, 1)] * d) for d in (4, 5, 7)]
    fixtures += [(4, list(combinations(range(4), 2))),
                 (6, [(u, v) for u in range(3) for v in range(3, 6)]),
                 (4, [(u, v) for u, v in combinations(range(4), 2)] + [(0, 1), (2, 3)])]
    counts = Counter()
    for n, edges in fixtures:
        check_sectors(n, edges, counts)
        for i in range(len(edges)):
            for row in modular_flows(n, edges[:i] + edges[i + 1:], 3, (-1, 1)):
                check_paths(n, edges, i, row, counts)
    persistent_sector(counts)
    check_chain(counts)
    assert counts['largest cube'] >= 2 and counts['nonempty forward obstructions']
    print(', '.join(f'{count} {label}' for label, count in sorted(counts.items())))


if __name__ == '__main__':
    main()

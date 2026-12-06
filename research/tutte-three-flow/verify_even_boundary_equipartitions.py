"""Check the socket pairing, four-edge cuts, and finite cycle trace counts."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def matchings(labels):
    if not labels:
        yield ()
        return
    a = labels[0]
    for i in range(1, len(labels)):
        for rest in matchings(labels[1:i]+labels[i+1:]):
            yield ((a, labels[i]),) + rest


def interval_masks(order):
    intervals = set()
    for start in range(len(order)):
        mask = 0
        for length in range(1, len(order)):
            mask |= 1 << order[(start + length-1) % len(order)]
            intervals.add(mask)
    return intervals


def crossings(bank, edges):
    return sum(((bank >> a) ^ (bank >> b)) & 1 for a, b in edges)


def cuts(vertices, edges):
    return {bank: crossings(bank, edges) for bank in range(1, (1 << vertices)-1)}


def find_circular_order(nodes, banks):
    banks = set(banks)
    first, rest = nodes[0], nodes[1:]
    for perm in permutations(rest):
        if len(perm) > 1 and perm[0] > perm[-1]:
            continue
        order = (first,) + perm
        if banks <= interval_masks(order):
            return order
    raise AssertionError(('no order', nodes, banks))


def good_matchings(labels, forbidden):
    # Each interval and its complement give the same test. Odd intervals always cross.
    full = sum(1 << i for i in labels)
    tested = [s for s in forbidden if s < (full ^ s) and s.bit_count() % 2 == 0]
    for pairs in matchings(labels):
        if all(crossings(s, pairs) for s in tested):
            yield pairs


def check_chord_counts():
    counts = []
    for k in range(1, 7):
        order = tuple(range(2*k))
        counts.append(sum(1 for _ in good_matchings(order, interval_masks(order))))
    assert counts == [1, 1, 4, 27, 248, 2830]
    return counts


def check_cycles():
    trace_tests = placements = 0
    for k in range(3, 7):
        n = 2*k
        accepted = 0
        for row in range(1 << n):
            demand = [2*((row >> (2*i)) & 3).bit_count()-2 for i in range(k)]
            for start in (1, 2):
                current = start
                for b in demand:
                    current = (current-b) % 3
                    if current == 0:
                        break
                else:
                    if current == start:
                        assert row.bit_count() == k
                        accepted += 1
                        break
        assert accepted == 3**k+1-2**k
        trace_tests += 1 << n
        # Both end bags intact on opposite sides: directly minimize over the entire cycle.
        edges = [(i, (i+1) % k) for i in range(k)]
        for bypass in (1, 2):
            bad = 0
            for inputs in combinations(range(n), k):
                input_mask = sum(1 << j for j in inputs)
                best = n+bypass
                for bank in range(1 << k):
                    bank_sockets = sum(3 << (2*i) for i in range(k) if bank >> i & 1)
                    width = crossings(bank, edges) + (input_mask ^ bank_sockets).bit_count() + bypass
                    best = min(best, width)
                bad += best < 4
                placements += 1
            assert bad == (k if bypass == 1 and k % 2 == 0 else 0)
    return trace_tests, placements


def socket_mask(bank, owners):
    return sum(1 << i for i, v in enumerate(owners) if bank >> v & 1)


def unit_flow(vertices, edges):
    # Enumerate chord signs only; vertex conservation uniquely fixes each tree edge.
    adjacency = [[] for _ in range(vertices)]
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i, 1))
        adjacency[v].append((u, i, -1))
    todo = [0]
    parent = {0: None}
    tree = set()
    for u in todo:
        for v, i, outward in adjacency[u]:
            if v not in parent:
                todo.append(v)
                parent[v] = (u, i, outward)
                tree.add(i)
    assert len(todo) == vertices
    chords = sorted(set(range(len(edges))) - tree)
    for signs in product((1, -1), repeat=len(chords)):
        div = [0]*vertices
        values = [0]*len(edges)
        for i, sign in zip(chords, signs):
            u, v = edges[i]
            values[i] = sign
            div[u] += sign
            div[v] -= sign
        for v in reversed(todo[1:]):
            u, i, outward = parent[v]
            if div[v] % 3 == 0:
                break
            values[i] = outward*(1 if div[v] % 3 == 1 else -1)
            div[u] += div[v]
        else:
            assert div[0] % 3 == 0
            return values
    raise AssertionError('no flow on this small four-edge-connected closure')


def check_physical(vertices, edges, owners, report):
    """Use every physical shore to verify the two successive pairings on this exterior."""
    widths = cuts(vertices, edges)
    if min(widths.values()) != 2:
        return
    sockets = {bank: socket_mask(bank, owners) for bank in widths}
    if min(w+sockets[bank].bit_count() for bank, w in widths.items()) < 4:
        return
    small = [bank for bank, w in widths.items() if w == 2]
    vertex_order = find_circular_order(tuple(range(vertices)), small)
    order = tuple(i for v in vertex_order for i, u in enumerate(owners) if u == v)
    red, blue = order[::2], order[1::2]
    red_mask = sum(1 << x for x in red)
    assert all(sockets[bank] & red_mask and sockets[bank] & ~red_mask for bank in small)
    red_only = {sockets[bank] for bank, w in widths.items()
                if w == 3 and not (sockets[bank] & ~red_mask)}
    assert 0 not in red_only and red_mask not in red_only
    assert all(not a & b or a & b in (a, b) for a, b in combinations(red_only, 2))
    report['exteriors'] += 1
    tested_flow = False
    report['non-singleton red-only banks'] += sum(s.bit_count() > 1 for s in red_only)
    first_only = list(good_matchings(red, interval_masks(red)))
    report['first-order choices missing a red three-cut'] += sum(
        any(not crossings(bank, pairs) for bank in red_only) for pairs in first_only)
    red_order = find_circular_order(red, red_only)
    for first in good_matchings(red, interval_masks(red) | interval_masks(red_order)):
        joined = edges + [(owners[a], owners[b]) for a, b in first]
        new_widths = cuts(vertices, joined)
        assert min(new_widths.values()) >= 3
        assert min(w+(sockets[bank] & ~red_mask).bit_count() for bank, w in new_widths.items()) >= 4
        blue_order = find_circular_order(blue, {sockets[bank] & ~red_mask for bank, w in new_widths.items()
                                                if w == 3})
        report['first pairings'] += 1
        for second in good_matchings(blue, interval_masks(blue_order)):
            final = joined + [(owners[a], owners[b]) for a, b in second]
            assert min(cuts(vertices, final).values()) >= 4
            report['final pairings'] += 1
            if not tested_flow:
                values = unit_flow(vertices, final)
                trace = [0]*len(owners)
                div = [0]*vertices
                for (u, v), sign in zip(edges, values):
                    div[u] += sign
                    div[v] -= sign
                for (a, b), sign in zip(first+second, values[len(edges):]):
                    trace[a], trace[b] = sign, -sign
                for v, sign in zip(owners, trace):
                    div[v] += sign
                assert all(x % 3 == 0 for x in div)
                assert sum(trace[i] for i in red) == sum(trace[i] for i in blue) == 0
                report['literal lifted flow tests'] += 1
                tested_flow = True


def check_physical_fixtures():
    rng = Random(641)
    report = Counter()
    for k in (4, 6):
        for _ in range(180):
            n = rng.randrange(4, 7)
            # The cycle makes these connected and bridgeless. Check the cap independently.
            edges = [(i, (i+1) % n) for i in range(n)]
            edges += [tuple(rng.sample(range(n), 2)) for _ in range(rng.randrange(1, n+2))]
            owners = tuple(rng.randrange(n) for _ in range(2*k))
            check_physical(n, edges, owners, report)
    # The three-cut on {0,4} has two red sockets separated in the first red order.
    fixed = [(0, 4)]*2 + [(0, 1), (0, 2), (4, 3)]
    fixed += [(1, 2), (2, 3), (3, 1)]*2 + [(3, 5)]*2
    check_physical(6, fixed, (0, 1, 2, 3, 4) + (5,)*7, report)
    assert report['non-singleton red-only banks'] > 0
    assert report['first-order choices missing a red three-cut'] > 0
    return dict(report)


def component_map(n, edges):
    roots = list(range(n))
    for a, b in edges:
        x, y = roots[a], roots[b]
        if x != y:
            roots = [x if t == y else t for t in roots]
    return roots


def bridge_prelude(n, exterior, links, report):
    # The supplied link list is a complete admissible pairing, by literal final cuts.
    def cap_check(inside, outside):
        for bank, width in cuts(n, inside).items():
            sockets = sum(((bank >> a) & 1) + ((bank >> b) & 1) for a, b in outside)
            assert width + sockets >= 4

    assert min(cuts(n, exterior+links).values()) >= 4
    old = exterior.copy()
    parts = component_map(n, old)
    initial = len(set(parts))
    remaining = []
    for a, b in links:
        if parts[a] == parts[b]:
            remaining.append((a, b))
        else:
            old.append((a, b))
            parts = component_map(n, old)
    assert len(old)-len(exterior) == initial-1
    report['disconnected exteriors'] += initial > 1
    cap_check(old, remaining)
    if len(old)-len(exterior) == len(links):
        return

    banks = [s for s, width in cuts(n, old).items() if width == 1]
    bridges = {i for i, edge in enumerate(old) if any(crossings(s, [edge]) for s in banks)}
    if not bridges:
        return
    report['bridge trees'] += 1
    parts = component_map(n, [e for i, e in enumerate(old) if i not in bridges])
    tree = {v: [] for v in parts}
    for i in bridges:
        a, b = (parts[x] for x in old[i])
        tree[a].append((b, i))
        tree[b].append((a, i))
    root = parts[0]
    depth = {root: 0}
    parent = {}
    queue = [root]
    for a in queue:
        for b, i in tree[a]:
            if b not in depth:
                depth[b], parent[b] = depth[a]+1, (a, i)
                queue.append(b)
    paths = []
    for j, (a, b) in enumerate(remaining):
        tips = [parts[a], parts[b]]
        halves = [[], []]
        while tips[0] != tips[1]:
            side = int(depth[tips[1]] > depth[tips[0]])
            vertex = tips[side]
            tips[side], edge = parent[vertex]
            halves[side].append((depth[vertex], edge))
        paths.extend((j, half) for half in halves if half)
    assert all(sum(any(e == b for _, e in p) for _, p in paths) >= 3 for b in bridges)
    chosen = set()
    needed = set(bridges)
    while needed:
        _, deepest = max((d, e) for _, path in paths for d, e in path if e in needed)
        possible = [(j, path) for j, path in paths if any(e == deepest for _, e in path)]
        j, best = min(possible, key=lambda a: a[1][-1][0])
        chosen.add(j)
        needed.difference_update(e for _, e in best)
    assert 3*len(chosen) <= 2*len(remaining)
    new = old + [e for j, e in enumerate(remaining) if j in chosen]
    assert min(cuts(n, new).values()) >= 2
    cap_check(new, [e for j, e in enumerate(remaining) if j not in chosen])


def check_bridge_covers():
    rng = Random(109)
    report = Counter()
    for _ in range(450):
        n = rng.randrange(3, 8)
        total = [(i, (i+1) % n) for i in range(n)]*2
        total += [tuple(rng.sample(range(n), 2)) for _ in range(rng.randrange(2*n))]
        old, links = [], []
        for edge in total:
            (old if rng.randrange(5) == 0 else links).append(edge)
        bridge_prelude(n, old, links, report)
    assert report['disconnected exteriors'] > 0 and report['bridge trees'] > 0
    return dict(report)


if __name__ == '__main__':
    print('Connected chord matching counts:', check_chord_counts())
    print('Cycle trace and socket placement tests:', check_cycles())
    print('Two-round physical cut tests:', check_physical_fixtures())
    print('Complete-splitting bridge cover tests:', check_bridge_covers())

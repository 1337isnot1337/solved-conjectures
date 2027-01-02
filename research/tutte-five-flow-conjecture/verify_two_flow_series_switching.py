"""Compare switching data, native reachability, and independently enumerated restorations."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

from verify_two_site_dipole_correlations import flows
from verify_two_subdivision_signing_sectors import insert, prism


def repeated(stars):
    return tuple(next(a for a in star if star.count(a) == 2) for star in stars)


def signs_repair(n, edges, marks, row, phase):
    """Choose either signed value in each magnitude as the positive class."""
    frozen = set()
    for i, (u, v) in enumerate(edges):
        if i not in marks and (phase[u] + phase[v]) % 5:
            if row[i] != phase[u]:
                frozen.add(u)
            if -row[i] % 5 != phase[v]:
                frozen.add(v)
    forward = [[] for _ in range(n)]
    matched = set()
    for i, (u, v) in enumerate(edges):
        if i in marks or u in frozen or v in frozen or (phase[u] + phase[v]) % 5:
            continue
        occupied = row[i] != phase[u]
        if occupied:
            matched.update((u, v))
        if (phase[u] in (1, 2)) == occupied:
            u, v = v, u
        forward[u].append(v)
    for first, second in (marks, marks[::-1]):
        pile = [u for u in edges[first] if u not in frozen and
                ((phase[u] in (1, 2)) != (u in matched))]
        ends = {u for u in edges[second] if u not in frozen and
                ((phase[u] in (1, 2)) == (u in matched))}
        seen = set(pile)
        for u in pile:
            for v in forward[u]:
                if v not in seen:
                    pile.append(v)
                    seen.add(v)
        if seen & ends:
            return True
    return False


def reach(start, adj):
    queue = list(start)
    seen = set(queue)
    for v in queue:
        for w in adj[v]:
            if w not in seen:
                queue.append(w)
                seen.add(w)
    return seen


def cyclic(sites, edges):
    parents = {v: v for v in sites}

    def root(v):
        while v != parents[v]:
            v = parents[v]
        return v

    for u, v in edges:
        if u in sites and v in sites:
            a, b = root(u), root(v)
            if a == b:
                return True
            parents[a] = b
    return False


def boundary(sites, edges):
    return sum((u in sites) != (v in sites) for u, v in edges)


def cyclic_width(n, edges):
    sites = set(range(n))
    widths = []
    for mask in range(1 << (n-1)):
        side = {v for v in sites if mask >> v & 1}
        if cyclic(side, edges) and cyclic(sites - side, edges):
            widths.append(boundary(side, edges))
    return min(widths, default=float("inf"))


def closed_order(n, edges, row, phase, width):
    """Return closed-order predictions, independently checking all antichains."""
    sites = set(range(n))
    frozen = set()
    for a, (u, v) in zip(row, edges):
        if (phase[u] + phase[v]) % 5:
            ends = [v for v, z in ((u, a), (v, -a % 5)) if z != phase[v]]
            assert len(ends) == 1
            frozen.update(ends)

    dimers = {}
    contacts = {}
    for i, (u, v) in enumerate(edges):
        if u in frozen or v in frozen:
            continue
        if row[i] != phase[u]:
            assert -row[i] % 5 != phase[v]
            dimers[u] = dimers[v] = i
        contacts[i] = (u, v) if phase[u] in (1, 2) else (v, u)
    assert set(dimers) == sites - frozen
    adj = {d: set() for d in dimers.values()}
    for u, v in contacts.values():
        adj[dimers[u]].add(dimers[v])
    paths = {d: reach([d], adj) for d in adj}
    comp = {d: min(e for e in paths[d] if d in paths[e]) for d in adj}
    blocks = {c: {v for v in dimers if comp[dimers[v]] == c} for c in comp.values()}
    # Strict predecessors have larger reachable sets in this acyclic order.
    order = sorted(blocks, key=lambda d: -len(paths[d]))
    budget = boundary(frozen, edges)
    for k in range(len(order) + 1):
        for chosen in combinations(order, k):
            if all(y not in paths[x] for x, y in combinations(chosen, 2)):
                assert sum(boundary(blocks[c], edges) for c in chosen) <= budget
    if 0 < budget < width:
        prefix = set()
        giant = set()
        for c in order:
            prefix.update(blocks[c])
            assert boundary(prefix, edges) <= budget
            if not giant and cyclic(prefix, edges):
                giant = blocks[c]
                assert len(giant) >= n - 2 * budget + 4
        if not giant:
            assert len(dimers) <= budget - 2
        distance_bound = 2 * ((budget // 2).bit_length() - 1)
        neighborhood = set(frozen)
        for _ in range(distance_bound):
            neighborhood.update({v for u, v in edges if u in neighborhood} |
                                {u for u, v in edges if v in neighborhood})
        assert sites - giant <= neighborhood

    predicted = {}
    for f, g in combinations(contacts, 2):
        u, v = contacts[f]
        w, z = contacts[g]
        if len({u, v, w, z}) == 4:
            predicted[f, g] = dimers[w] in paths[dimers[v]] or dimers[u] in paths[dimers[z]]
    return predicted, len(order), budget, len(dimers)


def replica_counts(n, edges, marks, native, restored, compare_classes):
    f, g = marks
    unmarked = [i for i in range(len(edges)) if i not in marks]
    start, stop = edges[f], edges[g]

    @lru_cache(None)
    def joined(mask):
        components = list(range(n))
        for bit, i in enumerate(unmarked):
            if mask >> bit & 1:
                u, v = edges[i]
                a, b = components[u], components[v]
                components = [a if c == b else c for c in components]
        left = {components[v] for v in start}
        return len(left) == 2 and {components[v] for v in stop} == left

    # Put the four half-edge values first, all measured in the old directions.
    expanded = []
    slots = []
    for i in range(len(edges)):
        slots.append(len(expanded))
        expanded.extend([i, i] if i in marks else [i])
    order = [slots[f], slots[f] + 1, slots[g], slots[g] + 1] + [slots[i] for i in unmarked]
    native_open = [(x[f], x[f], x[g], x[g]) + tuple(x[i] for i in unmarked) for x in native]
    restored_open = defaultdict(list)
    for row in restored:
        word = tuple(row[i] for i in order)
        restored_open[word[:4]].append(word)

    def key(x, y):
        mask = sum(1 << i for i, (a, b) in enumerate(zip(x[4:], y[4:])) if a != b)
        if not joined(mask):
            return None
        return tuple(tuple(sorted((a, b))) for a, b in zip(x, y)) if compare_classes else True

    native_data = Counter()
    for x, y in combinations(native_open, 2):
        if x[0] != y[0] and x[2] != y[2]:
            cls = key(x, y)
            if cls is not None:
                native_data[cls] += 2
    restored_data = Counter()
    for (a, b, c, d), words in list(restored_open.items()):
        for x in words:
            for y in restored_open.get((b, a, d, c), ()):
                cls = key(x, y)
                if cls is not None:
                    restored_data[cls] += 1
    assert native_data == restored_data
    count = sum(native_data.values())
    assert count > 0 and 4 * count <= len(restored) ** 2
    return count


def four_site_cut_check():
    edges = list(combinations(range(4), 2))
    shore = {0, 2}
    f = edges.index((0, 1))
    g = edges.index((2, 3))
    other = [i for i, (u, v) in enumerate(edges)
             if (u in shore) != (v in shore) and i not in (f, g)]

    def table(sites):
        counts = defaultdict(Counter)
        incident = [i for i, (u, v) in enumerate(edges) if u in sites or v in sites]
        for values in product(range(1, 5), repeat=len(incident)):
            row = dict(zip(incident, values))
            divergence = Counter()
            for i, value in row.items():
                u, v = edges[i]
                divergence[u] += value
                divergence[v] -= value
            if all(divergence[v] % 5 == 0 for v in sites):
                word = tuple(row[i] for i in other)
                counts[word][row[f]] += 1
        return counts

    a, b = table(shore), table(set(range(4)) - shore)
    same = crossed = 0
    for word in a.keys() & b.keys():
        for x, ax in a[word].items():
            for y, by in b[word].items():
                if x == y:
                    same += ax * by
                else:
                    crossed += ax * by
    assert same == sum(1 for _ in flows(4, edges, [0] * 4))
    assert crossed == sum(1 for _ in flows(6, insert(4, edges, f, g), [0] * 6))
    return same, crossed


def realized_pairings(n, edges, colors, marks, check_three_stars=False):
    """Build the matching witnesses, then check all cubic stars in the lifted graph."""
    def pairings(left):
        if not left:
            yield []
        for j in range(1, len(left)):
            for tail in pairings(left[1:j] + left[j+1:]):
                yield [(left[0], left[j])] + tail

    built = 0
    sample = None
    adjacent = [set() for _ in range(n)]
    for u, v in edges:
        adjacent[u].add(v)
        adjacent[v].add(u)
    for pairs in pairings(marks):
        before = built
        for choices in product((0, 1), repeat=len(pairs)):
            holes = set()
            for (f, g), bit in zip(pairs, choices):
                for e, side in ((f, bit), (g, 1-bit)):
                    holes.update(v for v in edges[e] if colors[v] == side)
            neighbors = [[] for _ in range(n)]
            for i, (u, v) in enumerate(edges):
                if u not in holes and v not in holes:
                    if colors[u]:
                        u, v = v, u
                    neighbors[u].append((v, i))
            previous = {}

            def augment(u, seen):
                for v, i in neighbors[u]:
                    if v not in seen:
                        seen.add(v)
                        if v not in previous or augment(previous[v][0], seen):
                            previous[v] = (u, i)
                            return True
                return False

            exists = all(augment(u, set()) for u in range(n) if not colors[u] and u not in holes)
            if check_three_stars:
                assert len(pairs) == 3
                isolated = any(adjacent[u] <= holes for u in range(n) if u not in holes)
                assert exists == (not isolated)
                if not exists:
                    continue
            else:
                assert exists
            matching = {i for _, i in previous.values()}
            stars = [[] for _ in range(n + len(marks))]
            split = {i: n + j for j, i in enumerate(marks)}
            physical = []
            values = []

            def add(u, v, a):
                physical.append((u, v))
                values.append(a % 5)
                stars[u].append(a % 5)
                stars[v].append(-a % 5)

            for i, (u, v) in enumerate(edges):
                def outward(w):
                    exceptional = i in matching or (i in split and w in holes)
                    return (1 if colors[w] == 0 else -1) * (-2 if exceptional else 1)
                if i in split:
                    add(u, split[i], outward(u))
                    add(split[i], v, -outward(v))
                else:
                    assert (outward(u) + outward(v)) % 5 == 0
                    add(u, v, outward(u))
            for (f, g), bit in zip(pairs, choices):
                add(split[f], split[g], -sum(stars[split[f]]))
                assert values[-1] == (2 if bit == 0 else 3)
            assert all(len(star) == 3 and all(star) and sum(star) % 5 == 0 for star in stars)
            built += 1
            sample = (physical, values, repeated(stars))
        if check_three_stars:
            assert built - before >= 4
    return built, sample


def check_multiple_reconnections():
    from verify_girth_twelve_cap_sections import JUMPS

    cube = prism(4)
    colors = [0, 1, 0, 1, 1, 0, 1, 0]
    cube_rows = sum(realized_pairings(8, cube, colors, marks)[0]
                    for marks in combinations(range(12), 4)
                    if len({v for i in marks for v in cube[i]}) == 8)
    assert cube_rows == 108

    n = 126
    edges = sorted({tuple(sorted((u, (u + j) % n))) for u in range(n)
                    for j in (1, JUMPS[u % len(JUMPS)])})
    colors = [u % 2 for u in range(n)]
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert colors[u] != colors[v]
        adj[u].add(v)
        adj[v].add(u)

    def distances(origin):
        queue = [origin]
        dist = {origin: 0}
        for u in queue:
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        return dist

    dist = [distances(u) for u in range(n)]
    for u, v in edges:
        adj[u].remove(v)
        adj[v].remove(u)
        assert distances(u)[v] >= 11
        adj[u].add(v)
        adj[v].add(u)
    # On the even bipartition B=A^2 satisfies B(B-6I)(B-2I)=3J.
    # Thus the second adjacency eigenvalue is at most sqrt(6)<49/20.
    for root in range(0, n, 2):
        vector = [int(u == root) for u in range(n)]
        for shift in (2, 6, 0):
            vector = [sum(vector[w] for v in adj[u] for w in adj[v]) - shift*vector[u]
                      for u in range(n)]
        assert vector == [3 if u % 2 == 0 else 0 for u in range(n)]
    # At s>=13, delta>=(3-sqrt(6))*s*(1-s/126)>6 for a smaller shore.
    # At s=12 a cyclic shore is a girth-twelve circuit.
    assert 11 * 13 * (126-13) > 6 * 20 * 126
    marks = []
    for i, (u, v) in enumerate(edges):
        separation = 4 if len(marks) == 1 else 3
        if all(dist[x][y] >= separation for j in marks for x in edges[j] for y in (u, v)):
            marks.append(i)
        if len(marks) == 6:
            break
    assert len(marks) == 6
    count, _ = realized_pairings(n, edges, colors, marks)
    assert count == 120
    # Choose one marked edge at each of the three neighbors of each of two
    # remote sites. Some paired sign words then force an actual isolated site.
    far = max((u for u in range(n) if colors[u] != colors[0]), key=dist[0].get)
    clustered = []
    used = set()
    for center in (0, far):
        for neighbor in sorted(adj[center]):
            choice = min(adj[neighbor] - {center} - used)
            clustered.append(edges.index(tuple(sorted((neighbor, choice)))))
            used.update((neighbor, choice))
    assert len(used) == 12
    clustered_count, _ = realized_pairings(n, edges, colors, clustered, check_three_stars=True)
    assert 60 <= clustered_count < 120
    _, (physical, row, phase) = realized_pairings(n, edges, colors, marks[:2])
    # A width <=6 cut shrinks to a forest of <=4 old sites on one side.
    # The new joining edge cannot create a cycle there at old distance >=4.
    predicted, blocks, budget, retained = closed_order(n+2, physical, row, phase, 7)
    assert blocks == 1 and budget == 6 and retained == n-2 and all(predicted.values())
    return cube_rows, count, clustered_count, len(predicted)


def check(n, edges, all_marks, replicas):
    native = [(tuple(row), repeated(stars)) for row, stars in flows(n, edges, [0] * n)]
    width = cyclic_width(n, edges)
    closed = [closed_order(n, edges, row, phase, width) for row, phase in native]
    comparisons = sum(len(pred) for pred, _, _, _ in closed)
    multiblock = sum(blocks > 1 for _, blocks, _, _ in closed)
    small_boundary = sum(0 < budget < width and retained > 0 for _, _, budget, retained in closed)
    print(f"  closed order: {comparisons} predictions, {multiblock} multiblock rows,"
          f" {small_boundary} nontrivial small boundaries")
    tests = signs = successful = count = 0
    for marks in combinations(range(len(edges)), 2):
        if set(edges[marks[0]]) & set(edges[marks[1]]):
            continue
        reconnection = insert(n, edges, *marks)
        restored = [(tuple(row), repeated(stars[:n]))
                    for row, stars in flows(n + 2, reconnection, [0] * (n + 2))]
        rescued = {phase for _, phase in restored}
        for (row, phase), (closed_pred, _, _, _) in zip(native, closed):
            if marks in closed_pred:
                assert closed_pred[marks] == (phase in rescued)
            predicted = signs_repair(n, edges, marks, row, phase)
            assert predicted == (phase in rescued)
            signs += 1
            successful += predicted
        if replicas:
            count += replica_counts(n, edges, marks, [x for x, _ in native],
                                    [x for x, _ in restored], n == 4)
        tests += 1
        if not all_marks:
            break
    return tests, signs, successful, count


if __name__ == "__main__":
    print("Simultaneous rows (cube, spaced cage, clustered cage), planted predictions:", check_multiple_reconnections())
    print("K4 cut counts (native, restored):", four_site_cut_check())
    fixtures = [
        ("K4", 4, list(combinations(range(4), 2)), True, True),
        ("triangular prism", 6, prism(3), True, True),
        ("cube", 8, prism(4), True, False),
        ("Petersen", 10, [(i, (i+1) % 5) for i in range(5)]
         + [(5+i, 5+(i+2) % 5) for i in range(5)] + [(i, 5+i) for i in range(5)],
         True, False),
    ]
    for name, n, edges, all_marks, replicas in fixtures:
        tests, signs, successful, count = check(n, edges, all_marks, replicas)
        print(f"{name}: {tests} marked pairs, {successful}/{signs} fixed-row repairs"
              + (f", {count} ordered replica witnesses" if replicas else ""))

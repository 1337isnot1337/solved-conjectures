"""Certify a four-pin obstruction with a zero pivot in the ternary five-flow sector.

Run python3 research/tutte-five-flow-conjecture/verify_ternary_pivot_fixture.py.
Both hosts use an explicit two-lift of the Tutte 12-cage, with ten ordinary edge
subdivisions and five matching holes. The first hole is the pivot.
"""

from itertools import combinations, product

from verify_girth_twelve_cap_sections import JUMPS, adjacency, girth
from verify_ternary_triple_restoration import divergence, integral_test


NEAR = ((0, 1), (0, 143), (0, 125), (128, 1), (28, 1))
FAR = ((68, 193), (202, 41), (132, 247), (44, 169), (240, 113))
SEPARATED_STARS = ((0, 1), (0, 143), (0, 125), (240, 241), (240, 103), (240, 113))
SEPARATED_FAR = ((160, 33), (108, 251), (202, 203), (94, 219))
PINNED = (0, 1, 1, -1, -1)


def fixture(separated):
    cage = sorted({tuple(sorted((v, (v + jump) % 126)))
                   for v in range(126) for jump in (1, JUMPS[v % len(JUMPS)])})
    assert len(cage) == 189
    ordinary = []
    marked_edges = SEPARATED_STARS + SEPARATED_FAR if separated else NEAR + FAR
    subdivided = {edge: 252 + i for i, edge in enumerate(marked_edges)}
    assert len(subdivided) == 10
    for i, (u, v) in enumerate(cage):
        voltage = (i * i + i // 5 + 3 * (i // 19)) % 2
        for sheet in (0, 1):
            a, b = u + 126 * sheet, v + 126 * (sheet ^ voltage)
            if a % 2:
                a, b = b, a
            assert a % 2 == 0 and b % 2 == 1
            if (a, b) in subdivided:
                mid = subdivided[a, b]
                ordinary.extend(((a, mid), (mid, b)))
            else:
                ordinary.append((a, b))
    if separated:
        # The pivot leaves the first source star and enters the second.
        holes = [(252, 255), (253, 258), (254, 259), (260, 256), (261, 257)]
    else:
        holes = [(252 + i, 257 + i) for i in range(5)]
    assert len(ordinary) == 388
    return 262, ordinary, holes


def reachable(graph, shore):
    start = min(shore)
    queue = [start]
    seen = {start}
    for v in queue:
        for w in graph[v] & shore:
            if w not in seen:
                seen.add(w)
                queue.append(w)
    return seen


class CutTest:
    """Truncated augmenting paths with the source and target sets contracted."""

    def __init__(self, order, edges, forward, backward):
        self.arcs = [[] for _ in range(order)]
        self.ends = []
        self.capacities = bytearray()
        for a, b in edges:
            i = len(self.ends)
            self.ends.extend((b, a))
            self.capacities.extend((forward, backward))
            self.arcs[a].append(i)
            self.arcs[b].append(i + 1)

    def run(self, sources, targets, limit, *, extrema=False):
        assert sources and targets and sources.isdisjoint(targets)
        residual = self.capacities.copy()
        value = 0
        while value < limit:
            via = [-1] * len(self.arcs)
            queue = list(sources)
            for v in sources:
                via[v] = -2
            hit = None
            for v in queue:
                for i in self.arcs[v]:
                    w = self.ends[i]
                    if via[w] != -1 or residual[i] == 0:
                        continue
                    via[w] = i
                    if w in targets:
                        hit = w
                        break
                    queue.append(w)
                if hit is not None:
                    break
            if hit is None:
                if not extrema:
                    return value
                # Every minimum shore contains the forward reachable vertices
                # and excludes all vertices with a residual path to a target.
                reverse = set(targets)
                reverse_queue = list(targets)
                for w in reverse_queue:
                    for i in self.arcs[w]:
                        v = self.ends[i]
                        if residual[i ^ 1] and v not in reverse:
                            reverse.add(v)
                            reverse_queue.append(v)
                return value, set(queue), set(range(len(via))) - reverse
            path = []
            while via[hit] >= 0:
                i = via[hit]
                path.append(i)
                hit = self.ends[i ^ 1]
            amount = min(limit - value, min(residual[i] for i in path))
            for i in path:
                residual[i] -= amount
                residual[i ^ 1] += amount
            value += amount
        assert not extrema, "a minimum-cut certificate needs a strict cutoff"
        return value


def check_cyclic_connectivity(graph, edges):
    # Enumerate all connected sets of four vertices by growing them one at a time.
    sets = {frozenset((v,)) for v in range(len(graph))}
    for _ in range(3):
        sets = {s | {w} for s in sets for v in s for w in graph[v] - s}
    anchors = []
    used = set()
    for vertices in sorted(tuple(sorted(s)) for s in sets):
        if used.isdisjoint(vertices):
            anchor = frozenset(vertices)
            anchors.append(anchor)
            used.update(anchor)
            if len(anchors) == 6:
                break
    assert len(anchors) == 6
    test = CutTest(len(graph), edges, 1, 1)
    count = 0
    for anchor in anchors:
        for candidate in sets:
            if anchor.isdisjoint(candidate):
                assert test.run(anchor, candidate, 6) == 6
                count += 1
    # A cut through five can split at most five vertex-disjoint connected
    # anchors. The side opposite an intact anchor contains a connected
    # four-set whenever it contains a cycle (the girth was checked).
    return len(sets), count


def terminals(holes, chosen, signs):
    sources, targets = set(), set()
    for i, sign in zip(chosen, signs):
        a, b = holes[i]
        if sign == -1:
            a, b = b, a
        sources.add(a)
        targets.add(b)
    return sources, targets


def component_sizes(graph, shore):
    remaining = set(shore)
    sizes = []
    while remaining:
        component = reachable(graph, remaining)
        sizes.append(len(component))
        remaining.difference_update(component)
    return sorted(sizes)


def check_relevant_cuts(n, ordinary, holes, separated):
    # An H-shore with u arcs going out and v coming in costs 2u+7v. Force
    # one end of each named hole on either side. A relevant shore crossing k
    # holes has cost <3k and is detected by its full end pattern.
    test = CutTest(n, ordinary, 2, 7)
    detected = {}
    total = 0
    for k in range(1, len(holes) + 1):
        for chosen in combinations(range(len(holes)), k):
            for signs in product((-1, 1), repeat=k):
                sources, targets = terminals(holes, chosen, signs)
                cost = test.run(sources, targets, 3 * k)
                if cost < 3 * k:
                    detected[chosen, signs] = cost
                total += 1
    triple_out = ((0, 1, 2), (1, 1, 1))
    triple_in = ((0, 3, 4), (-1, -1, -1))
    full = tuple(range(5))
    if separated:
        five_signs = [(r, 1, 1, -1, -1) for r in (-1, 1)]
    else:
        five_signs = [(1,) * 5, (-1,) * 5]
    expected = {triple_out: 6, triple_in: 6}
    expected.update({(full, signs): 12 for signs in five_signs})
    assert detected == expected and total == 242

    # Every ordinary cut cost is divisible by three by unit divergence.
    # Each detected minimum is exactly three below the threshold, hence
    # every relevant shore with that pattern is a minimizing shore.
    graph = adjacency(n, ordinary)
    all_vertices = set(range(n))
    for (chosen, signs), cost in detected.items():
        sources, targets = terminals(holes, chosen, signs)
        value, least, greatest = test.run(sources, targets, 3 * len(chosen), extrema=True)
        assert cost == value == 3 * len(chosen) - 3 and least == greatest
        opposite = all_vertices - least
        assert {i for i, (a, b) in enumerate(holes) if (a in least) != (b in least)} == set(chosen)
        assert sum(a in least and b in opposite for a, b in ordinary) == cost // 2
        assert not any(a in opposite and b in least for a, b in ordinary)
        if len(chosen) == 3:
            assert reachable(graph, least) == least and reachable(graph, opposite) == opposite
            small = min((least, opposite), key=len)
            center = 0 if chosen == (0, 1, 2) else (240 if separated else 1)
            assert small == graph[center] | {center}
        elif separated:
            # Neither five-hole minimum is an ordinary bond.
            assert component_sizes(graph, least) == [3, 4]
            assert reachable(graph, opposite) == opposite
        else:
            # These two five-hole bonds forbid only signs already ruled
            # out by one of the triples.
            assert reachable(graph, least) == least and reachable(graph, opposite) == opposite
            small = min((least, opposite), key=len)
            feeders = {128, 28} if signs[0] == 1 else {143, 125}
            assert small == {0, 1, 252, 253, 254, 255, 256} | feeders
            assert sum(a in small and b in small for a, b in ordinary) == len(small) - 1
    return total


def check_currents(n, ordinary, holes):
    unit = divergence(n, ordinary, [1] * len(ordinary))
    assert all(x in (-3, 0, 3) for x in unit)
    target = [5 * (x // 3) for x in unit]

    def routable(signs):
        return integral_test(n, ordinary, holes, signs, target, unit)

    # This first check uses zero current on the pivot, so it certifies the
    # projected transshipment rather than a nowhere-zero flow on all edges.
    assert routable(PINNED)
    supported = set()
    for signs in product((-1, 1), repeat=5):
        left = signs[:3] == (1, 1, 1)
        right = (signs[0], signs[3], signs[4]) == (-1, -1, -1)
        result = routable(signs)
        assert result == (not left and not right)
        if result:
            supported.add(signs)
    assert len(supported) == 24
    assert not any(signs[1:] == PINNED[1:] for signs in supported)
    for released in range(1, 5):
        extensions = [s for s in supported
                      if all(s[j] == PINNED[j] for j in range(1, 5) if j != released)]
        assert len(extensions) == 1
        assert extensions[0][0] == PINNED[released]
        assert extensions[0][released] == -PINNED[released]
    return len(supported)


def check_fixture(separated):
    n, ordinary, holes = fixture(separated)
    assert len({v for edge in holes for v in edge}) == 10
    edges = ordinary + holes
    graph = adjacency(n, edges)
    assert all(len(neighbors) == 3 for neighbors in graph)
    assert reachable(graph, set(range(n))) == set(range(n))
    actual_girth = girth(graph, edges)
    assert actual_girth >= 10
    supported = check_currents(n, ordinary, holes)
    patterns = check_relevant_cuts(n, ordinary, holes, separated)
    sets, cuts = check_cyclic_connectivity(graph, edges)
    name = "Separated sources" if separated else "Adjacent source and sink"
    print(f"{name}: {n} vertices, {len(edges)} edges, girth {actual_girth}, cyclic edge connectivity "
          f"at least 6 by {cuts} anchor cut tests on {sets} connected four-sets.")
    extra = ("both five-hole minima are disconnected; no higher relevant bonds" if separated else
             "two redundant five-hole six-arc bonds with nine-vertex tree shores")
    print(f"  {patterns} terminal-side patterns: two opposing triples, zero quartets; {extra}.")
    print(f"  {supported}/32 full sign profiles, zero pivot feasible, both restorations fail at four "
          "pins, and each single pin deletion has exactly one restoration.")


if __name__ == "__main__":
    for separate_sources in (False, True):
        check_fixture(separate_sources)

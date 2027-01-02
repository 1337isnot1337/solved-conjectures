"""Exact checks for the bundled-contact five-flow core, using Python 3."""

from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, product

UNITS = (1, 2, 3, 4)


def adjacent(edges):
    result = {}
    for u, v in edges:
        result.setdefault(u, []).append(v)
        result.setdefault(v, []).append(u)
    return result


def shortest(graph, outside, start, end):
    queue = deque([start])
    parent = {start: None}
    while queue:
        u = queue.popleft()
        if u == end:
            path = []
            while u is not None:
                path.append(u)
                u = parent[u]
            return path[::-1]
        for v in graph[u]:
            if v in outside and v not in parent:
                parent[v] = u
                queue.append(v)
    return None


def components(graph, sites):
    left = set(sites)
    count = 0
    while left:
        stack = [left.pop()]
        count += 1
        while stack:
            fresh = set(graph[stack.pop()]) & left
            left.difference_update(fresh)
            stack.extend(fresh)
    return count


class Absorption:
    def __init__(self, n, ordinary, ports, signs):
        self.n = n
        self.q = len(ports)
        self.edges = ordinary + [(u, n + i) for i, u in enumerate(ports)]
        self.graph = adjacent(self.edges)
        assert all(len(self.graph[u]) == 3 for u in range(n))
        mono = [(u, v) for u, v in ordinary if signs[u] == signs[v]]
        self.f = len(mono)
        self.sites = set(range(n, n + len(ports))) | {u for edge in mono for u in edge}
        self.steps = 0
        assert self.component_count() <= self.q + self.f
        assert len(self.sites) - self.q <= 2 * self.f
        assert len(self.cut()) <= self.q + 4 * self.f

    def component_count(self):
        return components(self.graph, self.sites)

    def cyclic(self):
        internal = sum(u in self.sites and v in self.sites for u, v in self.edges)
        return internal > len(self.sites) - self.component_count()

    def cut(self):
        return [(u, v) if u in self.sites else (v, u) for u, v in self.edges
                if (u in self.sites) != (v in self.sites)]

    def outside(self):
        return set(range(self.n)) - self.sites

    def merge(self, start, end):
        assert not self.cyclic()
        before = self.cut()
        owners = [v for _, v in before]
        assert start in owners and end in owners
        assert start != end or owners.count(start) >= 2
        path = shortest(self.graph, self.outside(), start, end)
        assert path and len(path) <= 20
        old_count = self.component_count()
        self.sites.update(path)
        self.steps += 1
        delta = len(self.cut()) - len(before)
        assert delta <= len(path) - 2
        assert self.steps <= self.q + self.f
        if not self.cyclic():
            assert self.component_count() < old_count
        assert len(self.sites) - self.q <= 20 * self.q + 22 * self.f
        assert len(self.cut()) <= 19 * self.q + 22 * self.f
        return len(path), delta

    def separated(self):
        owners = [v for _, v in self.cut()]
        for i, a in enumerate(owners):
            for b in owners[i + 1:]:
                path = shortest(self.graph, self.outside(), a, b)
                if path and len(path) <= 20:
                    return False
        return True


def check_mergers():
    length = 44
    rails = [(i + layer, (i + 1) % length + layer)
             for layer in (0, length) for i in range(length)]
    rungs = [(i, i + length) for i in range(length) if i not in (0, 19)]
    signs = [(i + layer) % 2 for layer in range(2) for i in range(length)]
    ladder = Absorption(2 * length, rails + rungs, [0, 19, length, length + 19], signs)
    assert ladder.merge(0, 19) == (20, 18)
    assert not ladder.cyclic()
    assert ladder.merge(length + 6, length + 7) == (2, 0)
    assert ladder.cyclic()

    edges = [(a, b) for a in range(3) for b in range(3, 6) if (a, b) != (0, 3)]
    tight = Absorption(6, edges, [0, 3], [0, 0, 0, 1, 1, 1])
    assert tight.merge(0, 3) == (4, 2)
    assert not tight.cyclic()
    owners = Counter(v for _, v in tight.cut())
    shared = next(v for v in owners if owners[v] >= 2)
    assert tight.merge(shared, shared)[0] == 1
    assert tight.cyclic() and tight.steps == tight.q + tight.f

    # Overlapping monochromatic edges and an initially cyclic absorbed set.
    triangle = [(0, 1), (1, 2), (2, 0)]
    initial = Absorption(3, triangle, [0, 1, 2], [0, 0, 0])
    assert initial.cyclic() and initial.steps == 0


def check_constants():
    ball = 3 * 2**22 - 2
    assert 2**(9 * 19) > (4 * 19 * ball)**5
    assert 2**9 * 19**5 > 20**5  # Ratio is strictly increasing for all B >= 19.
    for q, f in ((1, 0), (0, 1)):
        B, J = 19 * q + 22 * f, 20 * q + 22 * f
        assert J == B + q < 4 * B
        assert q + 8 * B == 153 * q + 176 * f
        assert 2 * f + 20 * (q + f) == J
        assert q + 4 * f + 18 * (q + f) == B

    def bounds(b):
        reserve = 8 * b // 15
        width = (8 * b + 25 * reserve + 3) // 4
        return 15 * (b + 4 * reserve), 47 * b, width, (16 * b + 2) // 3, 6 * b + 1 - b // 2

    for b in range(1, 31):
        usage, budget, width, ceiling, cyclic = bounds(b)
        assert usage <= budget < 60 * b
        assert width <= ceiling <= cyclic
        assert tuple(y - x for x, y in zip(bounds(b), bounds(b + 30))) == (1410, 1410, 160, 160, 165)

    # Stationary cubic probability exceeds 9/10 exactly when m>7b.
    for m, b in ((1, 0), (0, 1)):
        assert 10 * 3 * (m - b) - 9 * (3 * m - b) == 3 * (m - 7 * b)


def transfer_counts(n, edges, ports):
    """Independent physical enumeration: solve the tree for each chord/port word."""
    graph = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        graph[u].append((v, i))
        graph[v].append((u, i))
    order, parent = [0], {0: None}
    for u in order:
        for v, i in graph[u]:
            if v not in parent:
                parent[v] = (u, i)
                order.append(v)
    assert len(order) == n
    tree = {item[1] for item in parent.values() if item is not None}
    chords = [i for i in range(len(edges)) if i not in tree]
    counts = Counter()
    for word in product(UNITS, repeat=len(ports)):
        if sum(word) % 5:
            continue
        initial = [0] * n
        for u, x in zip(ports, word):
            initial[u] += x
        for values in product(UNITS, repeat=len(chords)):
            residual = initial.copy()
            for i, x in zip(chords, values):
                u, v = edges[i]
                residual[u] += x
                residual[v] -= x
            for v in reversed(order[1:]):
                if residual[v] % 5 == 0:
                    break
                u, _ = parent[v]
                residual[u] += residual[v]
            else:
                assert residual[0] % 5 == 0
                counts[word] += 1
    return counts


def check_support():
    square = [(0, 1), (1, 2), (2, 3), (3, 0)]
    square_rows = transfer_counts(4, square, [0, 1, 2, 3])
    assert len(square_rows) == 52
    physical = transfer_counts(6, square + [(0, 4), (2, 5)], [4, 4, 1, 5, 5, 3])
    contracted = transfer_counts(3, [(0, 1), (0, 2)], [1, 1, 0, 2, 2, 0])
    assert physical.keys() == contracted.keys()
    assert any(physical[w] != contracted[w] for w in physical)
    # A balanced word must also give a nonzero current on each cherry.
    expected = {w for w in product(UNITS, repeat=6)
                if sum(w) % 5 == 0 and (w[0] + w[1]) % 5 and (w[3] + w[4]) % 5}
    assert set(physical) == expected

    # Seven K3,3 blocks opened on one edge form a full two-port with
    # terminal distance 27.  Two sites carrying the original ports close it.
    piece = [(a, b) for a in range(3) for b in range(3, 6) if (a, b) != (0, 3)]
    piece_rows = transfer_counts(6, piece, [0, 3])
    assert piece_rows == {(x, 5 - x): 15 for x in UNITS}
    copies = 7
    edges = [(6 * i + u, 6 * i + v) for i in range(copies) for u, v in piece]
    edges += [(6 * i + 3, 6 * (i + 1)) for i in range(copies - 1)]
    left, right = 6 * copies, 6 * copies + 1
    edges += [(left, 0), (right, 6 * (copies - 1) + 3), (left, right)]
    signs = [int(j >= 3) for _ in range(copies) for j in range(6)] + [1, 0]
    fragment = Absorption(right + 1, edges, [left, right], signs)
    assert fragment.merge(left, right) == (2, 0)
    assert fragment.separated() and len(fragment.cut()) == 2 and not fragment.cyclic()
    contacts = [v for _, v in fragment.cut()]
    assert len(shortest(fragment.graph, fragment.outside(), *contacts)) - 1 == 27
    # Lifting the cut after block three costs exactly floor(b/2).  Each
    # shore has an intact four-cycle; deleting any one native edge keeps H
    # connected, so the exhibited widths 1 and 2 are actually minimal.
    shore = set(range(18))
    inside = fragment.outside()
    width = sum((u in shore) != (v in shore) for u, v in edges)
    inner_width = sum((u in shore) != (v in shore) for u, v in edges if u in inside and v in inside)
    assert (inner_width, width) == (1, 2)
    for shift in (0, 18):
        cycle = [shift + j for j in (1, 4, 2, 5)]
        assert all(b in fragment.graph[a] for a, b in zip(cycle, cycle[1:] + cycle[:1]))
    for i in range(len(edges)):
        graph = adjacent(edges[:i] + edges[i + 1:])
        assert components(graph, set(range(right + 1))) == 1
    reduced = transfer_counts(3, [(0, 1), (1, 2), (2, 0)], [1, 2])

    # Compute native multiplicities independently by composing labelled block
    # states, then checking the two outer cubic vertices.
    chained = piece_rows
    for _ in range(copies - 1):
        following = Counter()
        for (a, b), first_count in chained.items():
            for (c, d), last_count in piece_rows.items():
                if (b + c) % 5 == 0:
                    following[a, d] += first_count * last_count
        chained = following
    native = Counter()
    for (a, b), fillings in chained.items():
        for link in UNITS:
            x, y = (a - link) % 5, (b + link) % 5
            if x and y:
                native[x, y] += fillings
    assert native.keys() == reduced.keys()
    assert all(native[w] == 15**copies * reduced[w] for w in native)
    return len(physical), len(native)


def check_hub_cycles():
    # Aggregate all exterior currents at each site.  All balanced demands,
    # even those with zero entries, must extend over a short inner cycle.
    vectors = 0
    for length in (2, 3, 4, 5):
        attainable = {tuple((row[i - 1] - row[i]) % 5 for i in range(length))
                      for row in product(UNITS, repeat=length)}
        if length == 5:
            assert (1,) * length not in attainable
        else:
            targets = {values for values in product(range(5), repeat=length) if sum(values) % 5 == 0}
            assert targets == attainable
            vectors += len(targets)

    # Contract a triangle through hub 0.  This creates a parallel 2-cycle,
    # whose contraction leaves one hub.  Keep all four port labels fixed.
    original = transfer_counts(4, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)], [1, 3, 0, 0])
    intermediate = transfer_counts(2, [(0, 1), (0, 1)], [0, 1, 0, 0])
    final = transfer_counts(1, [], [0, 0, 0, 0])
    assert original.keys() == intermediate.keys() == final.keys() and len(final) == 52

    # Native forest path with a separate hub-neighbor leaf at every site.
    # These are separated by at least three.  The case k=1 separately
    # tests a single forest site with two ports, attaining order 2q-2.
    for k in range(1, 16):
        if k == 1:
            forest_edges, touched, ports, m = [], [0], [0, 0], 1
        else:
            forest_edges = [(i, i + 1) for i in range(k - 1)] + [(i, i + k) for i in range(k)]
            touched = list(range(k, 2 * k))
            ports, m = [0, k - 1] + touched, 2 * k
        deg = Counter(x for edge in forest_edges for x in edge)
        neighborhoods = [{a} | {u for e in forest_edges if a in e for u in e} for a in touched]
        assert sum(map(len, neighborhoods)) == len(set.union(*neighborhoods))
        assert all(deg[v] + ports.count(v) + (v in touched) == 3 for v in range(m))
        assert len(touched) + len(ports) == m + 2
        p_t = sum(v in touched for v in ports)
        assert 3 * len(touched) - p_t <= m <= 2 * len(ports) - 3
        if k != 1:
            assert m + 1 == 2 * len(ports) - 3
    return vectors


def check_contact_groups():
    # A summary is (port count, order, distance to nearest port, distance
    # to nearest hub neighbor).  Distances are capped at three.  Close the
    # rooted branch grammar to a fixed point for at most three true ports.
    def assemble(children, hub_wire, parent_wire):
        own = 3 - len(children) - hub_wire - parent_wire
        if own < 0 or any(a[3] + b[3] < 1 for a, b in combinations(children, 2)):
            return None
        if hub_wire and any(c[3] < 2 for c in children):
            return None
        return (own + sum(c[0] for c in children), 1 + sum(c[1] for c in children),
                0 if own else min([3] + [c[2] + 1 for c in children]),
                0 if hub_wire else min([3] + [c[3] + 1 for c in children]))

    branches = set()
    while True:
        new = {row for size in range(3) for children in combinations_with_replacement(branches, size)
               for wire in (0, 1) if (row := assemble(children, wire, 1)) and row[0] <= 3}
        assert all(1 <= h <= 3 and n <= 4 and near <= 1 for h, n, near, _ in new)
        assert all(n == 1 and hub == 0 for h, n, _, hub in new if h == 1)
        if new == branches:
            break
        branches = new
    # In a deepest subtree with at least four ports all child branches are
    # small. Their nearest representatives lie within four of one another.
    for size in range(4):
        for children in combinations_with_replacement(branches, size):
            for wire, parent in product((0, 1), repeat=2):
                row = assemble(children, wire, parent)
                if row and row[0] >= 4:
                    assert all(2 + a[2] + b[2] <= 4 for a, b in combinations(children, 2))

    # Actual cubic prism C12 x K2: remove top site 0 and open rung 6.
    # The five distinct owners form groups at distance five. Sweep columns,
    # retaining the two horizontal residues; a missing edge carries zero.
    pairs = [(i + side, (i + 1) % 12 + side) for side in (0, 12) for i in range(12)]
    pairs += [(i, i + 12) for i in range(12)]
    edges = [edge for edge in pairs if 0 not in edge and edge != (6, 18)]
    graph = adjacent(edges)
    assert min(len(shortest(graph, set(graph), a, b)) - 1
               for a in (1, 11, 12) for b in (6, 18)) == 5
    supported = set()
    for word in product(UNITS, repeat=5):
        if sum(word) % 5:
            continue
        top, bottom = [0] * 12, [0] * 12
        top[1], top[11], bottom[0], top[6], bottom[6] = word
        for initial in UNITS:
            states = {(0, initial)}
            for i in range(12):
                rungs = (0,) if i in (0, 6) else UNITS
                next_states = {((a - z - top[i]) % 5, (b + z - bottom[i]) % 5)
                               for a, b in states for z in rungs}
                states = {(a, b) for a, b in next_states if (a == 0) == (i in (0, 11)) and b}
            if (0, initial) in states:
                supported.add(word)
                break
    assert len(supported) == 204 and (4, 4, 4, 4, 4) in supported
    return len(branches), len(supported)


def check_small_kernels():
    # Pure finite arithmetic for the unbounded-girth step.  The cubic Moore
    # lower bounds for each parity obey M(g+2)=2M(g)+2, which preserves the
    # contradiction M(g)>2g-2 since g>=5.
    for g, lower in ((5, 1 + 3 * (1 + 2)), (6, 2 * (1 + 2 + 4))):
        assert lower > 2 * g - 2
        assert 2 * (2 * g - 2) + 2 >= 2 * (g + 2) - 2
    assert max(2 * g - 2 for g in (2, 3, 4)) == 6

    # Independent enumeration of all simple labelled cubic kernels up to
    # order six; the triple of parallel edges supplies the girth-two case.
    seen, sharp = 0, 0
    for n in (2, 4, 6):
        possible = tuple(combinations(range(n), 2))
        candidates = ([((0, 1),) * 3] if n == 2 else combinations(possible, 3 * n // 2))
        for edges in candidates:
            graph = adjacent(edges)
            if any(len(graph.get(v, [])) != 3 for v in range(n)):
                continue
            if components(graph, set(range(n))) != 1:
                continue
            cycles = set()
            for first in range(n):
                pending = [(first,)]
                while pending:
                    path = pending.pop()
                    for neighbor in graph[path[-1]]:
                        if neighbor == first:
                            if len(path) >= 3 or (len(path) == 2 and graph[first].count(path[1]) >= 2):
                                cycles.add(frozenset(path))
                        elif neighbor > first and neighbor not in path:
                            pending.append(path + (neighbor,))
            if any(a.isdisjoint(b) for a in cycles for b in cycles):
                continue
            girth = min(map(len, cycles))
            assert n <= 2 * girth - 2 and len(edges) - n + 1 <= 4
            seen += 1
            sharp += n == 6
    assert seen == 12 and sharp == 10

    # The extremal cubic kernel K3,3 has no two disjoint cycles. Each new
    # subdivision owner contributes a port, and adding a tree leaf via a
    # previous port contributes two new ports while consuming that old one.
    for subdivisions in range(1, 9):
        for leaves in range(7):
            core = [(a, b) for a in range(3) for b in range(3, 6)]
            edges = core[1:]
            path = [0] + list(range(6, 6 + subdivisions)) + [3]
            edges.extend(zip(path, path[1:]))
            ports = list(path[1:-1])
            n = 6 + subdivisions
            for _ in range(leaves):
                old = ports.pop()
                edges.append((old, n))
                ports.extend((n, n))
                n += 1
            graph = adjacent(edges)
            assert all(len(graph[v]) + ports.count(v) == 3 for v in range(n))
            assert len(edges) - n + 1 == 4 and n == len(ports) + 6
            while any(len(row) < 3 for row in graph.values()):
                v = min(graph, key=lambda u: len(graph[u]))
                row = graph.pop(v)
                for w in row:
                    graph[w].remove(v)
                if len(row) == 2:
                    a, b = row
                    graph[a].append(b)
                    graph[b].append(a)
            assert sorted((a, b) for a in graph for b in graph[a] if a < b) == core
    return seen


if __name__ == "__main__":
    check_constants()
    check_mergers()
    six, two = check_support()
    vectors = check_hub_cycles()
    kernels = check_small_kernels()
    branches, prism = check_contact_groups()
    print("Merger and first-cycle budgets, entropy and reserve inequalities passed.")
    print(f"Physical and contracted supports agree on {six} six-port and {two} two-port words.")
    print(f"Short-cycle contraction realizes all {vectors} balanced vectors; {kernels} small kernels passed.")
    print(f"Contact groups: {branches} exact small-branch summaries; all {prism} prism words lift.")

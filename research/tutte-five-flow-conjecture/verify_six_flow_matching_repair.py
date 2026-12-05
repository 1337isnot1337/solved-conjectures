"""Compare ternary-strand matching repair with literal physical circulations."""

from collections import Counter, defaultdict
from itertools import product


def circulation_basis(edges, n):
    neighbors = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        neighbors[u].append((i, v))
        neighbors[v].append((i, u))
    order = [0]
    parent = {0: None}
    for u in order:
        for i, v in neighbors[u]:
            if v not in parent:
                parent[v] = (i, u)
                order.append(v)
    tree = {i for i, _ in (parent[v] for v in order[1:])}
    basis = []
    for chord, (u, v) in enumerate(edges):
        if chord in tree:
            continue
        row = [0] * len(edges)
        net = [0] * n
        row[chord] = 1
        net[u], net[v] = 1, -1
        for vertex in reversed(order[1:]):
            i, prev = parent[vertex]
            row[i] = -net[vertex] if edges[i][0] == vertex else net[vertex]
            net[prev] += net[vertex]
        basis.append(row)
    return basis


def circulate(columns, values):
    return tuple(sum(x*y for x, y in zip(values, col)) for col in columns)


def trace_strands(t, edges, n):
    """Return source-to-sink paths, and free directed cycle components."""
    incoming = [[] for _ in range(n)]
    outgoing = [[] for _ in range(n)]
    head = {}
    for i, ((a, b), value) in enumerate(zip(edges, t)):
        if value:
            u, v = (a, b) if value == 1 else (b, a)
            outgoing[u].append(i)
            incoming[v].append(i)
            head[i] = v
    if any(not (incoming[v] or outgoing[v]) for v in range(n)):
        return None
    active = set(head)

    def walk(start):
        path = []
        i = start
        while i in active:
            active.remove(i)
            path.append(i)
            next_arcs = outgoing[head[i]]
            if len(next_arcs) != 1:
                break
            i = next_arcs[0]
        return path

    paths = []
    for u in range(n):
        if len(outgoing[u]) == 3:
            for i in outgoing[u]:
                strand = walk(i)
                paths.append((u, head[strand[-1]], strand))
    circles = []
    while active:
        circles.append(walk(min(active)))
    return paths, circles


def matching_exists(paths, multiplicities):
    """Ordinary bipartite matching by augmenting paths in the allowed support."""
    neighbors = defaultdict(list)
    for (u, v, _), weight in zip(paths, multiplicities):
        if weight:
            neighbors[u].append(v)
    owner = {}

    def augment(u, seen):
        for v in neighbors[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in owner or augment(owner[v], seen):
                owner[v] = u
                return True
        return False

    return all(augment(u, set()) for u in sorted({u for u, _, _ in paths}))


def check_prefix(t, edges, paths, circles, marks, signs):
    marked_out = {}
    for i, sign in zip(marks, signs):
        u, v = edges[i]
        marked_out[u], marked_out[v] = sign, -sign
    capacities = []
    degree = Counter()
    for u, v, strand in paths:
        ds = [0]
        for i in strand[:-1]:
            end = edges[i][1] if t[i] == 1 else edges[i][0]
            ds.append(ds[-1] - marked_out[end])
        high = max(ds)
        capacities.append(2 - high + min(ds))
        degree[u] += 1 - high
        degree[v] += 1 - high + ds[-1]
    for circle in circles:
        ds = [0]
        for i in circle:
            end = edges[i][1] if t[i] == 1 else edges[i][0]
            ds.append(ds[-1] - marked_out[end])
        if ds[-1] or max(ds) - min(ds) > 2:
            return set()
    feasible = set()
    # Unsubdivided strands accept all three weights. Prune as soon as
    # a physical vertex has met, or cannot reach, its prescribed degree.
    remaining = Counter()
    for (u, v, _), cap in zip(paths, capacities):
        remaining[u] += cap
        remaining[v] += cap

    def extend(i, weights):
        if i == len(paths):
            feasible.add(tuple(weights))
            return
        u, v, _ = paths[i]
        cap = capacities[i]
        remaining[u] -= cap
        remaining[v] -= cap
        low = max(0, degree[u] - remaining[u], degree[v] - remaining[v])
        high = min(cap, degree[u], degree[v])
        for w in range(low, high + 1):
            degree[u] -= w
            degree[v] -= w
            extend(i + 1, weights + [w])
            degree[u] += w
            degree[v] += w
        remaining[u] += cap
        remaining[v] += cap

    if min(capacities, default=0) >= 0:
        extend(0, [])
    return feasible


def terminal_table(paths, marks, t, edges, circles):
    dirty = [(u, v, strand) for u, v, strand in paths if len(strand) > 1]
    clean = [(u, v) for u, v, strand in paths if len(strand) == 1]
    terminal = {v for u, w, _ in dirty for v in (u, w)}
    interior = {v for u, w, _ in paths for v in (u, w)} - terminal
    traces = set()

    def choose(i, matched):
        if i == len(clean):
            if interior <= matched:
                traces.add(tuple(int(v in matched) for v in sorted(terminal)))
            return
        u, v = clean[i]
        choose(i + 1, matched)
        if u not in matched and v not in matched:
            choose(i + 1, matched | {u, v})

    choose(0, set())
    vertices = sorted(terminal)
    double = {tuple(a+b for a, b in zip(x, y)) for x in traces for y in traces}

    def solve(signs):
        marked_out = {}
        for edge, sign in zip(marks, signs):
            u, v = edges[edge]
            marked_out[u], marked_out[v] = sign, -sign

        def prefix(path, closed=False):
            ds = [0]
            for edge in path if closed else path[:-1]:
                end = edges[edge][1] if t[edge] == 1 else edges[edge][0]
                ds.append(ds[-1] - marked_out[end])
            return ds

        for circle in circles:
            d = prefix(circle, True)
            if d[-1] or max(d) - min(d) > 3:
                return False
        capacity = []
        deficit = Counter()
        for u, v, strand in dirty:
            d = prefix(strand)
            high = max(d)
            capacity.append(3 - high + min(d))
            deficit[u] += high
            deficit[v] += high - d[-1]
        x_deg = dict.fromkeys(vertices, 1)
        y_deg = {v: 2-deficit[v] for v in vertices}
        if any(d < 0 for d in y_deg.values()):
            return False

        def extend(i):
            if i == len(dirty):
                return (tuple(x_deg[v] for v in vertices) in traces and
                        tuple(y_deg[v] for v in vertices) in double)
            u, v, _ = dirty[i]
            for x in range(min(1, x_deg[u], x_deg[v], capacity[i]) + 1):
                for y in range(min(y_deg[u], y_deg[v], capacity[i] - x) + 1):
                    x_deg[u] -= x
                    x_deg[v] -= x
                    y_deg[u] -= y
                    y_deg[v] -= y
                    found = extend(i + 1)
                    x_deg[u] += x
                    x_deg[v] += x
                    y_deg[u] += y
                    y_deg[v] += y
                    if found:
                        return True
            return False

        return extend(0)
    return solve


def check_graph(n, ring_step):
    rings = [list(range(n)), [n + i*ring_step % n for i in range(n)]]
    edges = [(ring[i], ring[(i + 1) % n]) for ring in rings for i in range(n)]
    edges += [(i, i + n) for i in range(n)]
    basis = circulation_basis(edges, 2*n)
    columns = list(zip(*basis))
    signed_units = []
    ternary = defaultdict(list)
    five_flows = set()
    for values in product(range(-2, 3), repeat=len(basis)):
        row = circulate(columns, values)
        mod5 = tuple(x % 5 for x in row)
        if all(mod5):
            five_flows.add(mod5)
        if max(map(abs, row)) > 2:
            continue
        t = tuple((x + 1) % 3 - 1 for x in row)
        ternary[t].append(row)
        if max(map(abs, row)) <= 1:
            signed_units.append(row)
    recovered = set()
    counts = Counter()
    for t, lifts in ternary.items():
        layout = trace_strands(t, edges, 2*n)
        if layout is None:
            continue
        paths, circles = layout
        marks = [i for i, x in enumerate(t) if not x]
        extended_test = terminal_table(paths, marks, t, edges, circles)
        extended_signs = set()
        for rows in ternary.values():
            for c in rows:
                signs = tuple(c[i] for i in marks)
                if signs in extended_signs or any(abs(sign) != 1 for sign in signs):
                    continue
                if any(v*ci > 1 for v, ci in zip(t, c)):
                    continue
                if any(all((si+2*ci) % 5 for si, ci in zip(s, c)) for s in lifts):
                    extended_signs.add(signs)
        physical = defaultdict(set)
        for c in signed_units:
            signs = tuple(c[i] for i in marks)
            if 0 in signs:
                continue
            weights = tuple(1 - max(t[i]*c[i] for i in strand) for _, _, strand in paths)
            physical[signs].add(weights)
            feasible = matching_exists(paths, weights)
            good = False
            for s in lifts:
                fused = tuple((si + 2*ci) % 5 for si, ci in zip(s, c))
                if all(fused):
                    good = True
                    recovered.add(fused)
            assert feasible == good
            h = 3*len({u for u, _, _ in paths}) - sum(weights)
            assert 0 <= h <= len(marks)
            assert feasible or h >= 3
            counts["tests"] += 1
            counts["hall failures"] += int(not feasible)
        for signs in product((-1, 1), repeat=len(marks)):
            assert physical[signs] == check_prefix(t, edges, paths, circles, marks, signs)
            assert extended_test(signs) == (signs in extended_signs)
            if signs in extended_signs and not any(matching_exists(paths, w) for w in physical[signs]):
                counts["extra sign choices from the extended test"] += 1
            counts["global support tests"] += 1
    assert recovered == five_flows
    counts["five-flows"] = len(recovered)
    return counts


def check_marked_network():
    """Test every boundary pattern, including the hidden marked signs and a free ring."""
    paths = ((0, 1, 2), (3, 4, 5))
    ring = (6, 7, 8, 9)
    marks = ((0, 7), (1, 4), (2, 9), (3, 6), (5, 8))
    boundary = 10  # All fixed boundary stubs can share a balance vertex.

    def admit(arcs):
        residual = defaultdict(Counter)
        delta = Counter()
        for u, v, low, high, parity in arcs:
            low += (low - parity) % 2
            high -= (high - parity) % 2
            if low > high:
                return False
            delta[u] += low
            delta[v] -= low
            residual[u][v] += (high-low)//2
        if any(b % 2 for b in delta.values()):
            return False
        source, sink = 11, 12
        for v, b in delta.items():
            if b < 0:
                residual[source][v] += -b//2
            elif b > 0:
                residual[v][sink] += b//2
        while any(residual[source].values()):
            prev = {source: None}
            queue = [source]
            for u in queue:
                for v, cap in residual[u].items():
                    if cap and v not in prev:
                        prev[v] = u
                        queue.append(v)
            if sink not in prev:
                return False
            v = sink
            while v != source:
                u = prev[v]
                residual[u][v] -= 1
                residual[v][u] += 1
                v = u
        return True

    direct = set()
    for signs in product((-1, 1), repeat=len(marks)):
        outgoing = {}
        for (u, v), sign in zip(marks, signs):
            outgoing[u], outgoing[v] = sign, -sign

        def partials(vertices):
            values = [0]
            for v in vertices:
                values.append(values[-1] - outgoing[v])
            return values

        rd = partials(ring)
        if rd[-1] or max(rd) - min(rd) > 3:
            continue
        choices = []
        for path in paths:
            ds = partials(path)
            choices.append([(x, start, start+ds[-1]) for x in (0, 1)
                            for start in range(-2, 2)
                            if -2 <= start+min(ds) and start+max(ds) <= 1-x])
        direct.update(product(*choices))

    states = list(product((0, 1), range(-2, 2), range(-2, 2)))
    passed = 0
    for pattern in product(states, repeat=len(paths)):
        arcs = [(u, v, -1, 1, 1) for u, v in marks]
        for path, (x, start, end) in zip(paths, pattern):
            vertices = (boundary, *path, boundary)
            for i, (u, v) in enumerate(zip(vertices, vertices[1:])):
                low, high = -2, 1-x
                if i == 0 or i == len(path):
                    value = start if i == 0 else end
                    low, high = max(low, value), min(high, value)
                arcs.append((u, v, low, high, (start+i) % 2))
        ok = any(admit(arcs + [(v, ring[(i+1) % len(ring)], -2, 1, (phase+i) % 2)
                               for i, v in enumerate(ring)]) for phase in (0, 1))
        assert ok == (pattern in direct)
        passed += ok
    assert 0 < passed < len(states)**len(paths)
    print(f"Marked-part network: {len(states)**len(paths)} port patterns, {passed} feasible")


if __name__ == "__main__":
    check_marked_network()
    for name, n, step in (("triangular prism", 3, 1), ("cube", 4, 1), ("Petersen", 5, 2)):
        print(name, dict(check_graph(n, step)))

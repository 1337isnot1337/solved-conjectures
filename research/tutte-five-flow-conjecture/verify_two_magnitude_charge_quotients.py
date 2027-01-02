"""Check the finite labeled base for the two residual charge quotients."""
from collections import Counter, defaultdict, deque
from itertools import product


def base():
    edges = []
    signs = (-1, 1)

    for s, b in product(signs, repeat=2):
        def vertex(*label):
            return (s, b, *label)

        edges.append((vertex(1, "p"), vertex(-1, "p"), -2 * s))
        for q, j in product(signs, range(2)):
            middle = vertex(q, "q", j)
            edges.append((vertex(q, "p"), middle, s * q))
            for i in range(2):
                leaf = vertex(q, "leaf", j, i)
                cap = vertex(q, "cap", j, i)
                tail = vertex(q, "tail", j, i)
                edges.extend([(middle, leaf, -2 * s * q), (leaf, cap, -s * q),
                              (cap, tail, 2 * s * q)])
                edges.append((leaf, (s, -b, q, "tail", j, i), -s * q))
                if s == 1:
                    edges.extend([(tail, (-s, -b, q, "tail", j, i), s * q),
                                  (cap, (-s, -b, q, "cap", j, i), 2 * s * q)])
    return edges


def reach(adj, start):
    seen = {start}
    queue = [start]
    while queue:
        for v in adj[queue.pop()]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return seen


def forest(vertices, links):
    parent = {v: v for v in vertices}
    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for a, b in links:
        ra, rb = root(a), root(b)
        if ra == rb:
            return False
        parent[ra] = rb
    return True


def bipartite_matching(adj, colors):
    partner = {}
    def augment(v, seen):
        for w in adj[v]:
            if w in seen:
                continue
            seen.add(w)
            if w not in partner or augment(partner[w], seen):
                partner[w] = v
                return True
        return False
    for v in adj:
        if colors[v] == 0:
            assert augment(v, set())
    return {frozenset(pair) for pair in partner.items()}


def routable(arcs, supply):
    """Unit-capacity paths between the positive and negative terminals."""
    source, sink = "source", "sink"
    residual = defaultdict(set)
    for v, out in arcs.items():
        residual[v].update(out)
    for v, value in supply.items():
        if value == 1:
            residual[source].add(v)
        if value == -1:
            residual[v].add(sink)
    for _ in range(sum(v == 1 for v in supply.values())):
        pred = {source: None}
        todo = deque([source])
        while todo and sink not in pred:
            v = todo.popleft()
            for w in residual[v]:
                if w not in pred:
                    pred[w] = v
                    todo.append(w)
        if sink not in pred:
            return False
        v = sink
        while v != source:
            w = pred[v]
            residual[w].remove(v)
            residual[v].add(w)
            v = w
    return True


def check():
    edges = base()
    assert len(set(frozenset((a, b)) for a, b, _ in edges)) == len(edges) == 180
    adj = defaultdict(dict)
    for a, b, value in edges:
        adj[a][b] = value
        adj[b][a] = -value
    assert len(adj) == 120 and len(reach(adj, next(iter(adj)))) == 120
    types = {}
    for v, out in adj.items():
        assert len(out) == 3 and sum(out.values()) % 5 == 0
        small = sum(abs(x) == 1 for x in out.values())
        assert small in (1, 2)
        types[v] = small
    for i in (1, 2):
        assert forest(adj, [(a, b) for a, b, h in edges if abs(h) == i])
        assert forest(adj, [(a, b) for a, b, _ in edges if types[a] == types[b] == i])
    colors = {next(iter(adj)): 0}
    queue = deque(colors)
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            if w not in colors:
                colors[w] = 1 - colors[v]
                queue.append(w)
            assert colors[w] != colors[v]
    matching = bipartite_matching(adj, colors)
    second = defaultdict(dict)
    for a, b, _ in edges:
        value = -2 if frozenset((a, b)) in matching else 1
        if colors[a]:
            value = -value
        second[a][b] = value
        second[b][a] = -value
    # Split one central edge per patch; keep all added zero wires out of H.
    marks = [(i,) for i in range(4)]
    for (s, side), mark in zip(product((-1, 1), repeat=2), marks):
        a, b = (s, side, 1, "p"), (s, side, -1, "p")
        value = second[a].pop(b)
        second[b].pop(a)
        second[a][mark] = second[mark][b] = value
        second[b][mark] = second[mark][a] = -value
        current = adj[a].pop(b)
        adj[b].pop(a)
        adj[a][mark] = adj[mark][b] = current
        adj[b][mark] = adj[mark][a] = -current
        for end in (a, b):
            assert len({j for v, j in adj[end].items() if v != mark}) == 1
    for t in (1, -1, 2, -2):
        arcs = {v: [w for w, x in out.items() if (x + t) % 5] for v, out in adj.items()}
        reverse = {v: [w for w in out if v in arcs[w]] for v, out in adj.items()}
        for mark in marks:
            assert set(marks) & reach(arcs, mark) == {mark}
        unassigned = set(adj)
        charges = Counter()
        while unassigned:
            v = next(iter(unassigned))
            block = reach(arcs, v) & reach(reverse, v)
            unassigned.difference_update(block)
            boundary = [x for v in block for w, x in adj[v].items() if w not in block]
            if len(boundary) == 5 and len(set(boundary)) == 1:
                charges[boundary[0]] += 1
        assert charges[t] >= (8 if abs(t) == 1 else 4)
        assert charges[-t] >= (8 if abs(t) == 1 else 4)
        print(f"Increment {t:+d}: mutually unreachable marks; five-edge component counts {dict(sorted(charges.items()))}")
    assert all(sum(out.values()) == 0 for out in second.values())
    directed = {v: [w for w, value in out.items() if value > 0] for v, out in second.items()}
    balanced = [b for b in product((-1, 0, 1), repeat=len(marks)) if sum(b) == 0]
    assert all(routable(directed, dict(zip(marks, b))) for b in balanced)
    print(f"All {len(balanced)} balanced unit-demand vectors on the four actual marks are routable.")
    print("Connected simple bipartite cubic base: 120 vertices, 180 edges; four forest tests passed.")


if __name__ == "__main__":
    check()

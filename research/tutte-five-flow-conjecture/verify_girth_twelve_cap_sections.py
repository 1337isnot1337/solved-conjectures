"""Check incompatible fixed flow sections and the minimum cyclic cut at girth twelve."""

from collections import deque
from itertools import combinations

# LCF data for the Tutte 12-cage, as in Sage's Tutte12Cage().
JUMPS = (17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11,
         -21, -57, 59, -17)
DELETED = {0, 1, 16, 17, 18, 28, 108, 124, 125}
PAIRS = [(0, 4), (1, 6), (2, 8), (3, 9)]
TRIPLE = (5, 7, 10)

# 170 ordinary currents in lexicographic edge order, followed by eleven port
# currents in increasing owner order. Decode B before reversing its orientations.
A = (
    "441324341242314413422211331431331224312244433112344221244314"
    "232141342134132434124342344424321124133142311241431242323441"
    "332323441334241333134314221344344324132132141421322233313122"
    "3"
)
B = (
    "133344223421112443132434441122112434243221421342234443441341"
    "331231224431334422431211334414321431243234441343143112241422"
    "112321124331231233434314224124133431412431421434321321412334"
    "1"
)

# Vertices 0..116 are on the first copy, 117..233 on the second. The last
# tuple records outgoing edges, incoming edges and required divergence.
CERTIFICATES = [
    (1, 1, [84, 101, 102, 124, 125, 185, 186, 199, 200, 201, 202, 203, 218, 219, 228], (11, 10, -30)),
    (1, 2, [8, 102, 163, 207, 208, 209, 219, 220, 221], (7, 4, -10)),
    (2, 1, [23, 24, 140, 161], (4, 2, -5)),
    (2, 2, [14, 122, 131, 132], (3, 3, -10)),
]


def adjacency(order, edges):
    graph = [set() for _ in range(order)]
    for a, b in edges:
        assert a != b and b not in graph[a]
        graph[a].add(b)
        graph[b].add(a)
    return graph


def distances(graph, start, omitted=None):
    seen = {start: 0}
    queue = deque([start])
    while queue:
        a = queue.popleft()
        for b in graph[a]:
            if b not in seen and (a, b) != omitted and (b, a) != omitted:
                seen[b] = seen[a] + 1
                queue.append(b)
    return seen


def girth(graph, edges):
    return min(1 + distances(graph, a, (a, b)).get(b, len(graph)) for a, b in edges)


def divergence(encoded, scale, edges, ports, order):
    currents = [scale * int(a) % 5 for a in encoded]
    assert len(currents) == len(edges) + len(ports) and all(1 <= x <= 4 for x in currents)
    terminal = currents[len(edges):]
    assert all(terminal[i] + terminal[j] == 5 for i, j in PAIRS)
    assert sorted(terminal[i] for i in TRIPLE) == ([1, 1, 3] if scale == 1 else [1, 2, 2])
    balance = [0] * order
    for (a, b), x in zip(edges, currents):
        balance[a] += x
        balance[b] -= x
    for a, x in zip(ports, terminal):
        balance[a] += x
    assert all(d % 5 == 0 for d in balance)
    return balance


def cyclic_cut_certificate(graph, edges):
    # Unit-capacity undirected edges are stored as pairs of residual arcs.
    arcs = [[] for _ in graph]
    for i, (a, b) in enumerate(edges):
        arcs[a].append((b, 2 * i))
        arcs[b].append((a, 2 * i + 1))

    used = set()
    blocks = []
    for root in range(len(graph)):
        if root in used:
            continue
        queue = [root]
        reached = {root}
        for a in queue:
            for b, _ in arcs[a]:
                if b not in used and b not in reached:
                    reached.add(b)
                    queue.append(b)
                    if len(queue) == 10:
                        break
            if len(queue) == 10:
                break
        if len(queue) == 10:
            used.update(reached)
            blocks.append(queue)
            if len(blocks) == 12:
                break
    assert len(blocks) == 12 and len(used) == 120

    def cut_extrema(source, target):
        residual = bytearray([1]) * (2 * len(edges))
        for value in range(12):
            parent = [None] * len(graph)
            queue = list(source)
            for a in source:
                parent[a] = (a, -1)
            reached = None
            for a in queue:
                for b, arc in arcs[a]:
                    if parent[b] is not None or not residual[arc]:
                        continue
                    parent[b] = (a, arc)
                    if b in target:
                        reached = b
                        break
                    queue.append(b)
                if reached is not None:
                    break
            if reached is None:
                # Every minimum source side contains its forward residual
                # reachability set and avoids reverse reachability from target.
                least = {v for v in range(len(graph)) if parent[v] is not None}
                can_reach_target = set(target)
                reverse_queue = list(target)
                for v in reverse_queue:
                    for w, arc in arcs[v]:
                        if w not in can_reach_target and residual[arc ^ 1]:
                            can_reach_target.add(w)
                            reverse_queue.append(w)
                greatest = set(range(len(graph))) - can_reach_target
                return value, least, greatest
            while parent[reached][1] >= 0:
                prev, arc = parent[reached]
                residual[arc] -= 1
                residual[arc ^ 1] += 1
                reached = prev
        return 12, None, None

    balls = [{a} | graph[a] | set().union(*(graph[b] for b in graph[a]))
             for a in range(len(graph))]
    assert all(len(ball) == 10 for ball in balls)
    checked = tight = 0
    n = len(graph) // 2
    planted = (set(range(n)), set(range(n, 2 * n)))
    for block in blocks:
        for ball in balls:
            if ball.isdisjoint(block):
                value, least, greatest = cut_extrema(block, ball)
                assert value >= 11
                if value == 11:
                    assert least == greatest and least in planted
                    tight += 1
                checked += 1
    assert (checked, tight) == (2256, 336)
    print(f"Checked {checked} block/ball pairs. The {tight} tight cases all give the planted split.")


def main():
    cage_edges = {tuple(sorted((i, (i + shift) % 126)))
                  for i in range(126) for shift in (1, JUMPS[i % len(JUMPS)])}
    surviving = sorted(set(range(126)) - DELETED)
    index = {v: i for i, v in enumerate(surviving)}
    edges = sorted((index[a], index[b]) for a, b in cage_edges if a in index and b in index)
    n = len(surviving)
    graph = adjacency(n, edges)
    ports = [i for i, neighbors in enumerate(graph) if len(neighbors) == 2]
    assert (n, len(edges), len(ports)) == (117, 170, 11)
    assert all(len(neighbors) in (2, 3) for neighbors in graph)
    assert len(distances(graph, 0)) == n and girth(graph, edges) == 12
    assert min(distances(graph, a)[b] for a, b in combinations(ports, 2)) == 6

    joined = edges + [(n + b, n + a) for a, b in edges] + [(a, n + a) for a in ports]
    double = adjacency(2 * n, joined)
    assert len(distances(double, 0)) == 234 and all(len(neighbors) == 3 for neighbors in double)
    assert girth(double, joined) == 12
    cyclic_cut_certificate(double, joined)

    for s, t, vertices, expected in CERTIFICATES:
        required = divergence(A, s, edges, ports, n) + [-v for v in divergence(B, t, edges, ports, n)]
        shore = set(vertices)
        outgoing = sum(a in shore and b not in shore for a, b in joined)
        incoming = sum(a not in shore and b in shore for a, b in joined)
        demand = sum(required[v] for v in shore)
        assert (outgoing, incoming, demand) == expected
        assert outgoing - 4 * incoming > demand
        print(f"Scales ({s}, {t}): minimum cut divergence {outgoing - 4 * incoming}, required {demand}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    main()

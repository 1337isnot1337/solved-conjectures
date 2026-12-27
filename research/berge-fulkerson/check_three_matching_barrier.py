"""Finite cross-checks for the three-position obstruction. Python 3, no packages."""

from collections import deque
from itertools import combinations, product

INDICES = frozenset("123456")
# LCF data for the Harries graph, verified directly below.
# https://github.com/sagemath/sage/blob/5311c3a3e7a29a72373067975c6ba44016f3d3bd/src/sage/graphs/generators/smallgraphs.py
LCF = (-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29)


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def small_example():
    """Three five-edge paths and six copies of a two-terminal graph."""
    legs = [
        ("123", "6", "345", "2", "561"),
        ("456", "3", "612", "5", "234"),
        ("", "1234", "", "1456", ""),
    ]
    edges = {}

    def add(u, v, indices):
        key = tuple(sorted((u, v)))
        require(u != v and key not in edges, "loop or repeated edge")
        edges[key] = frozenset(indices)

    missing = {}
    for j, leg in enumerate(legs):
        path = [0, *range(2 + 4 * j, 6 + 4 * j), 1]
        for u, v, label in zip(path, path[1:], leg):
            add(u, v, label)
        for i, v in enumerate(path[1:-1]):
            missing[v] = INDICES.difference(leg[i], leg[i + 1])

    for j, (x, y) in enumerate([(2, 7), (3, 6), (4, 9), (5, 8), (10, 11), (12, 13)]):
        offset = 14 + 70 * j
        first = missing[x]
        require(first == missing[y] and len(first) == 2, "incompatible ports")
        rest = sorted(INDICES - first)
        second, third = rest[:2], rest[2:]
        add(x, offset, first)
        add(y, offset + 1, first)
        for i in range(70):
            if i:  # Delete rim edge 0--1.
                add(offset + i, offset + (i + 1) % 70, first if i % 2 == 0 else second)
            other = (i + LCF[i % 14]) % 70
            require((other + LCF[other % 14]) % 70 == i, "inconsistent chord")
            if i < other:
                add(offset + i, offset + other, third)
    return edges


def check_graph(edges):
    neighbors = [[] for _ in range(434)]
    for (u, v), label in edges.items():
        neighbors[u].append((v, label))
        neighbors[v].append((u, label))
    for star in neighbors:
        require(len(star) == 3, "degree")
        require(sorted(i for _, label in star for i in label) == sorted(INDICES),
                "not six perfect matchings")

    girth = len(neighbors) + 1
    for start in range(len(neighbors)):
        dist = {start: 0}
        parent = {start: None}
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v, _ in neighbors[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    queue.append(v)
                elif parent[u] != v and parent[v] != u:
                    girth = min(girth, dist[u] + dist[v] + 1)
        require(len(dist) == len(neighbors), "not connected")
    require(girth == 10, "wrong girth")
    require(all((dist[u] - dist[v]) % 2 == 1 for u, v in edges), "not bipartite")
    require(sum(abs(len(s) - 2) for s in edges.values()) == 20, "wrong objective")
    require([v for v, star in enumerate(neighbors) if all(len(s) != 2 for _, s in star)]
            == [0, 1], "wrong trivalent defects")
    return dist


def check_strict_minimum(edges, dist):
    # A simple directed cycle is an alternating cycle. Scaling by n and
    # subtracting 1 per arc makes a zero or negative original cost negative.
    n = len(dist)
    for i in sorted(INDICES):
        arcs = []
        for (u, v), label in edges.items():
            if dist[u] % 2:
                u, v = v, u
            delta = 1
            if i in label:
                u, v = v, u
                delta = -1
            cost = abs(len(label) + delta - 2) - abs(len(label) - 2)
            arcs.append((u, v, n * cost - 1))
        potential = [0] * n
        for _ in range(n - 1):
            changed = False
            for u, v, w in arcs:
                if potential[v] > potential[u] + w:
                    potential[v] = potential[u] + w
                    changed = True
            if not changed:
                break
        require(all(potential[v] <= potential[u] + w for u, v, w in arcs),
                f"nonpositive exchange at position {i}")


def check_theta():
    triples = [frozenset(t) for t in combinations(sorted(INDICES), 3)]
    walk = []
    for triple in triples:
        if walk and not walk[-1] & triple:
            walk.append(frozenset((min(walk[-1]), *sorted(triple)[:2])))
        walk.append(triple)

    def leg(odd):
        labels = [odd[0]]
        for cur in odd[1:]:
            labels.extend([frozenset([min(INDICES - labels[-1] - cur)]), cur])
        return labels

    p = leg(walk)
    q = leg([INDICES - s for s in walk])
    r = [frozenset("3456" if i % 2 else "") for i in range(len(p))]
    for path in (p, q, r):
        for a, b in zip(path, path[1:]):
            require(not (a & b) and len(a | b) == 4, "invalid leg")
    for i in (0, -1):
        require(p[i] | q[i] | r[i] == INDICES and not p[i] & q[i], "invalid branch")

    # Relax all constraints except edge capacities and the vertex equations.
    for k in range(4):
        for positions in combinations(sorted(INDICES), k):
            changed = set(positions)
            choices = []
            for path in (p, q, r):
                options = set(range(-k, k + 1))
                for j, label in enumerate(path):
                    old = len(label & changed)
                    options = {d for d in options if 0 <= old + (-1)**j * d <= k}
                choices.append(options)
            feasible = {d for d in product(*choices) if sum(d) == 0}
            require(feasible == {(0, 0, 0)}, "a capacity constraint failed")
    return len(p)


if __name__ == "__main__":
    example = small_example()
    check_strict_minimum(example, check_graph(example))
    print("434 vertices, 651 edges, girth 10, objective 20, six strict exchange certificates")
    print(f"Theta legs of length {check_theta()}, all 42 subsets of at most three positions checked")

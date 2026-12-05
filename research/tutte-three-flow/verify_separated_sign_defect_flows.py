"""Realize separated-defect balancing choices by tails on physical quintic edges."""

from collections import Counter, deque
from itertools import permutations, product


def edge(a, b):
    return tuple(sorted((a, b)))


def adjacency(vertices, edges):
    graph = {v: set() for v in vertices}
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    return graph


def make_graph():
    size = 80
    vertices = set(range(2*size))
    edges = {edge(a, size+(a+s) % size) for a in range(size) for s in (0, 1, 4, 10, 18)}
    graph = adjacency(vertices, edges)
    holes = size, size+size//2
    left, right = (sorted(graph[v]) for v in holes)
    vertices.difference_update(holes)
    edges = {pair for pair in edges if all(v in vertices for v in pair)}
    graph = adjacency(vertices, edges)
    partners = next(p for p in permutations(right)
                    if all(not (graph[a] & graph[b]) for a, b in zip(left, p)))
    majority = [edge(a, b) for a, b in zip(left, partners)]
    edges.update(majority)
    graph = adjacency(vertices, edges)
    busy = {v for pair in majority for v in pair}
    forbidden = busy.union(*(graph[v] for v in busy))
    clean = [pair for pair in sorted(edges) if not forbidden.intersection(pair)]
    first = clean[0]
    second = next(pair for pair in clean if all(x != y and y not in graph[x] for x in first for y in pair)
                  and not graph[first[0]].intersection(graph[pair[0]])
                  and not graph[first[1]].intersection(graph[pair[1]]))
    edges.difference_update((first, second))
    extra = edge(first[0], second[0]), edge(first[1], second[1])
    edges.update(extra)
    graph = adjacency(vertices, edges)
    used = busy.union(first, second)
    forbidden = used.union(*(graph[v] for v in used))
    proper = next(pair for pair in sorted(edges) if not forbidden.intersection(pair))
    assert all(len(row) == 5 for row in graph.values())
    assert all(not graph[u].intersection(graph[v]) for u, v in edges)
    assert {pair for pair in edges if (pair[0] < size) == (pair[1] < size)} == set(majority + list(extra))
    objects = majority + list(extra) + [proper]
    for i, pair in enumerate(objects):
        for other in objects[i+1:]:
            assert all(v != w and w not in graph[v] for v in pair for w in other)
    return vertices, sorted(edges), majority, extra, proper


def assign_tails(vertices, edges, positives):
    # Follow alternating edges to a site with an unused tail slot.
    capacity = {v: 4 if v in positives else 1 for v in vertices}
    out_edges = {v: set() for v in vertices}
    tails = []
    for i, pair in enumerate(edges):
        predecessors = {v: None for v in pair}
        queue = deque(pair)
        while queue:
            v = queue.popleft()
            if len(out_edges[v]) < capacity[v]:
                break
            for j in out_edges[v]:
                a, b = edges[j]
                w = a if v == b else b
                if w not in predecessors:
                    predecessors[w] = v, j
                    queue.append(w)
        else:
            return None
        while predecessors[v] is not None:
            u, j = predecessors[v]
            out_edges[u].remove(j)
            out_edges[v].add(j)
            tails[j] = v
            v = u
        out_edges[v].add(i)
        tails.append(v)
    assert Counter(tails) == capacity
    assert all(tail in pair for tail, pair in zip(tails, edges))
    return tuple(tails)


def main():
    vertices, edges, five, opposite, clean = make_graph()
    initial = {v for v in vertices if v < 80}
    flip_pair = [()] + list(product(*opposite))
    orientations = set()
    for choose_edge, choose_end, two, both in product(five, range(2), flip_pair, ((), clean)):
        flip = {choose_edge[choose_end], *two, *both}
        positives = initial ^ flip
        assert 2*len(positives) == len(vertices)
        tails = assign_tails(vertices, edges, positives)
        assert tails is not None
        orientations.add(tails)
    assert len(orientations) == 100
    print(f'{len(vertices)} vertices, {len(edges)} edges, seven defects, '
          f'all {len(orientations)} balanced modes realized on original edges')


if __name__ == '__main__':
    main()

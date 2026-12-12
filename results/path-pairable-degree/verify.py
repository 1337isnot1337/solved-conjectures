"""Finite checks for the routing ingredients. Only the standard library is used."""

from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random


def color(edges, b):
    """Proper bipartite edge coloring by alternating two colors."""
    used = defaultdict(dict)
    palette = set(range(b))
    colors = []
    for i, (x, y) in enumerate(edges):
        start, end = (0, x), (1, y)
        a = min(palette - used[start].keys())
        c = min(palette - used[end].keys())
        if a != c:
            v, step = start, c
            path = []
            while step in used[v]:
                j, w = used[v][step]
                path.append((j, v, w, step))
                v, step = w, a + c - step
            assert v != end
            for j, v, w, old in path:
                del used[v][old], used[w][old]
            for j, v, w, old in path:
                new = a + c - old
                colors[j] = new
                used[v][new], used[w][new] = (j, w), (j, v)
        assert c not in used[start] and c not in used[end]
        colors.append(c)
        used[start][c], used[end][c] = (i, end), (i, start)
    for side in (0, 1):
        assert len({(e[side], c) for e, c in zip(edges, colors)}) == len(edges)
    return colors


def drop(word, i):
    return word[:i] + word[i + 1:]


def audit(paths, words, layers, b):
    """Independently build the simple graph and check all physical edges."""
    graph = set()
    for word in words:
        for j in range(len(layers) - 1):
            a, c = layers[j:j + 2]
            left = word if a is None else drop(word, a)
            right = word if c is None else drop(word, c)
            for i, k in product(range(b), repeat=2):
                edge = (j, left, i, right, k)
                assert edge not in graph
                graph.add(edge)
    used = set()
    for path in paths:
        assert len(path) == len(layers)
        for j, ((x, i), (y, k)) in enumerate(zip(path, path[1:])):
            edge = (j, x, i, y, k)
            assert edge in graph and edge not in used
            used.add(edge)
    return len(used)


def main_network(words, b, requests):
    d = len(words[0])
    paths = [[(x, i)] for (x, i), _ in requests]
    for j in range(d + 1):
        visits = defaultdict(list)
        for t, ((x, _), (y, _)) in enumerate(requests):
            word = y[:j] + x[j:]
            visits[drop(word, j) if j < d else word].append(t)
        for group, indices in visits.items():
            count = Counter()
            edges = []
            for t in indices:
                y, k = requests[t][1]
                if j == d:
                    batch = k
                else:
                    batch = (y[j], count[y[j]] // b)
                    count[y[j]] += 1
                    assert count[y[j]] <= b * b
                edges.append((paths[t][-1], batch))
            for t, lane in zip(indices, color(edges, b)):
                paths[t].append((group, lane))
    for path, (start, end) in zip(paths, requests):
        path.append(end)
        assert path[0] == start and path[-1] == end
    return audit(paths, words, [None, *range(d), None, None], b)


def reserve(paths, radices):
    if len(radices) == 1:
        return [[x, (), y] for x, y in paths]
    cols = color([(x[1:], y[1:]) for x, y in paths], radices[0])
    answer = [None] * len(paths)
    for c in range(radices[0]):
        group = [i for i, value in enumerate(cols) if value == c]
        smaller = [(paths[i][0][1:], paths[i][1][1:]) for i in group]
        for i, inner in zip(group, reserve(smaller, radices[1:])):
            x, y = paths[i]
            answer[i] = [x, inner[0], *((c,) + w for w in inner[1:-1]), inner[-1], y]
    return answer


if __name__ == "__main__":
    rng = Random(1541)
    edges = tests = 0
    for radices in [(2, 2), (2, 3), (2, 2, 2)]:
        words = list(product(*map(range, radices)))
        layers = list(range(len(radices)))
        orders = permutations(words) if len(words) <= 6 else (
            rng.sample(words, len(words)) for _ in range(40))
        for order in orders:
            pairs = list(zip(words, order))
            paths = reserve(pairs, radices)
            assert [(p[0], p[-1]) for p in paths] == pairs
            edges += audit([[(w, 0) for w in p] for p in paths], words,
                           [None, *layers, *layers[-2::-1], None], 1)
            tests += 1
    print(f"Reserve: {tests} permutations, {edges} edge uses")
    choices = [{(i + a) % 7 for a in (1, 2, 4)} for i in range(7)]
    for i, j in product(range(7), repeat=2):
        assert choices[i] & choices[j]
        assert not (i in choices[j] and j in choices[i])

    # Superpose b^2 bijections whose mixed words are permutations at every cut.
    edges = tests = 0
    for radices, b in [((2, 3), 2), ((3, 2, 3), 3), ((2, 3, 2, 2), 4)]:
        words = list(product(*map(range, radices)))
        for _ in range(12):
            inputs = {w: rng.sample(list(range(b)) * b, b * b) for w in words}
            outputs = {w: rng.sample(list(range(b)) * b, b * b) for w in words}
            requests = []
            for t in range(b * b):
                order = [rng.sample(range(q), q) for q in radices]
                for x in words:
                    y = tuple(p[a] for p, a in zip(order, x))
                    requests.append(((x, inputs[x][t]), (y, outputs[y][t])))
            rng.shuffle(requests)
            for length in (len(requests), len(requests) * 2 // 3):
                edges += main_network(words, b, requests[:length])
                tests += 1
    print(f"Main: {tests} assignments, {edges} edge uses")

"""Check the simultaneous shift directly on the uncompressed sets of rows."""

from collections import deque
from itertools import product


def check(n, p):
    width = 2 * n - 1 + (2 * n + p - 2) // (p - 1)
    half = [n + p] + [2 * (n + j) + 1 for j in range(p)]
    layers = []
    # Build each row by the original single-coordinate splits.
    for t in range(1, 2 * n + 1):
        layer = []
        for u in product((0, 1), repeat=p):
            a, rest = t, []
            for bit in u:
                rest.append(2 * a - bit)
                a += 2 * bit
            raw = t + (t - sum(u) + p - 2) // (p - 1)
            h = max(1, min(width, raw))
            for b in (0, 1):
                row = (a, *(v + 2 * b for v in rest), 2 * h - b)
                assert all(1 <= v <= 2 * r for v, r in zip(row, half + [width]))
                layer.append(row)
        layers.append(layer)

    rows = [row for layer in layers for row in layer]
    assert len(set(rows)) == len(rows)
    low, high = set(), set()
    for t, boundary in ((0, low), (-1, high)):
        for row in layers[t]:
            if not any(v in (1, 2 * r) for v, r in zip(row, half)):
                boundary.add(row)
                assert row[-1] == (1 if t == 0 else 2 * width)

    # Do not use the weight description of missing pairs in this test.
    graph = {row: [] for row in rows}
    for t, layer in enumerate(layers):
        for other in layers[t:t + 2]:
            for x, y in product(layer, other):
                if x == y or any(abs(a - b) == 1 for a, b in zip(x[:-1], y[:-1])):
                    continue
                assert abs(x[-1] - y[-1]) == 1
                graph[x].append(y)
                graph[y].append(x)
    distance = {x: 0 for x in low}
    queue = deque(low)
    while queue:
        x = queue.popleft()
        for y in graph[x]:
            if y not in distance:
                distance[y] = distance[x] + 1
                queue.append(y)
    assert min(distance.get(x, float('inf')) for x in high) == 2 * width - 1
    return len(rows)


if __name__ == '__main__':
    cases = list(product(range(1, 8), range(2, 6))) + [(1, 7), (2, 7), (13, 3)]
    count = sum(check(n, p) for n, p in cases)
    print(f'{len(cases)} expansions, {count} rows, all distances and labels verified')

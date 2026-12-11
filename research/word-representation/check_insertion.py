"""Check the two-vertex insertion construction using finite count paths."""

from collections import Counter
from itertools import combinations, islice

from check_schedule import samples
from check_tours import reaches, semi_transitive


def costs(n, arcs, rel):
    def c(u, v):
        if u == v or (u, v) in rel:
            return 0
        return 2 if (v, u) in rel and (v, u) not in arcs else 1

    return [[c(u, v) for v in range(n)] for u in range(n)]


def path(vertices, d, checkpoints):
    def legal(h):
        return all(h[v] - h[u] <= d[u][v] for u in vertices for v in vertices)

    h = checkpoints[0].copy()
    assert legal(h)
    out = [h.copy()]
    for target in checkpoints[1:]:
        assert legal(target)
        assert all(h[u] <= target[u] for u in vertices)
        while h != target:
            for u in vertices:
                if h[u] < target[u] and all(
                        h[u] - h[v] < d[v][u] for v in vertices if v != u):
                    h[u] += 1
                    out.append(h.copy())
                    break
            else:
                raise AssertionError("No legal increment")
    return out


def old_path(rest, d, h):
    # Use translates of all rows of the restricted matrix,
    # interpolating back to the initial vector plus a constant.
    targets = [h.copy()]
    t = h[rest[0]]
    for i, u in enumerate(rest):
        if i:
            t += d[rest[i - 1]][u]
        targets.append({v: t + d[u][v] for v in rest})
    k = max(1, max(targets[-1][v] - h[v] for v in rest))
    targets.append({v: h[v] + k for v in rest})
    return k, path(rest, d, targets)


def insert(vertices, d, x, y, adjacent, anchor):
    rest = [v for v in vertices if v not in (x, y)]
    t = {v: 0 for v in rest}
    if len(vertices) <= 5:
        if max(d[y]) == 2:
            t = {v: d[y][v] - 1 for v in rest}
        elif max(d[v][x] for v in vertices) == 2:
            t = {v: 1 - d[v][x] for v in rest}
    k, old = old_path(rest, d, t)
    start = {**t, x: 0, y: -1}
    finish = {v: start[v] + 1 + int(v in (x, y)) for v in vertices}
    py = {v: d[y][v] - 1 for v in vertices}
    my = {v: 1 - d[v][y] for v in vertices}
    px = {v: d[x][v] for v in vertices}
    mx = {v: 2 - d[v][x] for v in vertices}
    targets = [start, py]
    if anchor == 'sink':
        targets.append(dict.fromkeys(vertices, 0))
    targets.extend([px, my] if adjacent else [my, px])
    if anchor == 'source':
        targets.append(dict.fromkeys(vertices, 1))
    targets.extend([mx, finish])
    for h in old:
        targets.append({v: max([finish[v]] + [1 + h[i] - d[v][i] for i in rest])
                        for v in vertices})
    targets.append({v: start[v] + k + 1 for v in vertices})
    full = path(vertices, d, targets)
    if anchor:
        assert any(len(set(h.values())) == 1 for h in full)

    word = [next(i for i in vertices if g[i] != h[i])
            for h, g in zip(full, full[1:])]
    assert Counter(word) == {v: k + 1 for v in vertices}
    for a, b in combinations(vertices, 2):
        diffs = [h[b] - h[a] for h in full]
        assert min(diffs) == -d[b][a] and max(diffs) == d[a][b]
        pair = [v for v in word if v == a or v == b]
        assert all(i != j for i, j in zip(pair, pair[1:])) == (d[a][b] + d[b][a] == 1)


def run(n):
    vs = range(n)
    count = Counter()
    for edges in islice(samples(n), None if n <= 5 else 80):
        rel = reaches(n, edges)
        if not semi_transitive(edges, rel):
            continue
        d = costs(n, edges, rel)
        sources = set(vs) - {v for u, v in edges}
        sinks = set(vs) - {u for u, v in edges}
        for x in sources:
            for y in sinks - {x}:
                adjacent = (x, y) in edges
                if adjacent:
                    if any(d[x][v] + d[v][y] > 1 for v in vs):
                        continue
                elif (x, y) in rel:
                    continue
                anchor = None
                if all(d[y][v] <= 1 for v in vs):
                    anchor = 'sink'
                elif all(d[v][x] <= 1 for v in vs):
                    anchor = 'source'
                insert(vs, d, x, y, adjacent, anchor)
                count[adjacent, bool(anchor)] += 1
    print(n, *(count[a, b] for a in (False, True) for b in (False, True)), flush=True)


if __name__ == '__main__':
    for n in range(3, 10):
        run(n)

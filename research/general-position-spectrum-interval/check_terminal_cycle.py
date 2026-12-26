"""Test the one-move construction on a terminal induced five-cycle."""
from itertools import combinations


def check(ok, *details):
    if not ok:
        raise ValueError(details)


def forbidden(n, arcs):
    dist = [[n]*n for _ in range(n)]
    for i in range(n):
        dist[i][i] = 0
    for i, j in arcs:
        dist[i][j] = 1
    for v, row in enumerate(dist):
        for other in dist:
            if other[v] < n:
                for j in range(n):
                    other[j] = min(other[j], other[v]+row[j])
    return {frozenset((x, y, z))
            for x in range(n) for z in range(n) if 2 <= dist[x][z] < n
            for y in range(n) if y not in (x, z)
            and dist[x][y] + dist[y][z] == dist[x][z]}


def verify(a, prefix, links):
    n = a+5
    first = {v: min((i for i, j in links if j == v), default=a) for v in range(a, n)}
    cycle = list(range(a, n))
    if max(first.values()) < a:
        w = max(cycle, key=first.get)
    else:
        w = next(v for v in cycle if first[v] == a and
                 any(first[a+(v-a+e) % 5] < a for e in (-1, 1)))
    i = w-a
    if first[a+(i-1) % 5] > first[a+(i+1) % 5]:
        cycle.reverse()
    i = cycle.index(w)
    r, u, w, v, s = (cycle[(i+j) % 5] for j in range(-2, 3))
    x = first[u]
    check(x < a and first[v] <= first[w], links)
    arcs = prefix | links | {(r, u), (w, u), (w, v), (v, s), (r, s)}
    bad = forbidden(n, arcs)
    check(not any(t <= {x, r, u, w, v} for t in bad), arcs)
    larger = [set(m) for m in combinations(range(n), 6)
              if not any(t.issubset(m) for t in bad)]
    if not larger:
        return 0
    check(all(r in m for m in larger), arcs)
    changed = {(j, i) if i == r else (i, j) for i, j in arcs}
    after = forbidden(n, changed)
    check(all(not any(t <= m-{r} for t in after) for m in larger), changed)
    check(all(any(t.issubset(m) for t in after)
              for m in combinations(range(n), 6)), changed)
    return 1


if __name__ == "__main__":
    total = moved = 0
    for a in range(1, 4):
        optional = [(i, j) for i in range(a) for j in range(a, a+5)
                    if (i, j) != (a-1, a)]
        for chord in range(2 if a == 3 else 1):
            prefix = {(i, i+1) for i in range(a-1)}
            if chord:
                prefix.add((2, 0))
            for bits in range(1 << len(optional)):
                links = {(a-1, a)} | {e for i, e in enumerate(optional) if bits >> i & 1}
                moved += verify(a, prefix, links)
                total += 1
    check((total, moved) == (33296, 11970), total, moved)
    print("ordered graphs, sink moves", total, moved)

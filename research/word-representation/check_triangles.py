"""Build triangle schedules and verify every two-letter projection."""

from itertools import permutations
from random import Random

from check_half import verify
from check_tours import reaches, semi_transitive


def test(m, matched, seed, helpers=0):
    rng = Random(seed)
    # In the paired construction the first helpers triangles supply
    # separators. The next m triangles carry marks.
    assert 0 <= helpers <= m and (matched or not helpers)
    selected = range(helpers, helpers + m)
    r = helpers + m + 2
    s = set(range(m + 1))
    f = list(range(m + 1, 2*m + 2))
    p = list(range(2*m + 2, 2*m + 2 + r))
    paid = p[-1] + 1
    sources = set(range(paid + 1))
    t = list(range(paid + 1, paid + 1 + m))
    w, b = t[-1] + 1, t[-1] + 2
    y = list(range(b + 1, b + 1 + r))
    v = list(range(y[-1] + 1, y[-1] + 1 + r))
    z = v[-1] + 1
    n = z + 1
    vs = range(n)

    edges = {(paid, z), (w, b), (0, z)}
    for i in range(m):
        edges.update({(f[i], t[i]), (i+1, t[i])})
        if matched and i >= helpers:
            edges.add((f[i], y[i + helpers]))
    edges.update((a, w) for a in f + p)
    for i in range(r):
        edges.update({(p[i], y[i]), (p[i], v[i]), (y[i], v[i]), (w, v[i])})
        for a in s:
            if rng.randrange(2):
                edges.add((a, v[i]))
        for a in p[:i]:
            if rng.randrange(2):
                edges.add((a, y[i]))
        if i == 0 or rng.randrange(2):
            edges.add((y[i], z))
    if not matched:
        edges.update((a, z) for a in f[:-1] if rng.randrange(2))
    rel = reaches(n, edges)
    assert semi_transitive(edges, rel)
    assert sources == set(vs) - {j for i, j in edges}
    c = [[0 if i == j or (i, j) in rel else
          2 if (j, i) in rel and (j, i) not in edges else 1
          for j in vs] for i in vs]
    # Minimum cost follows from the source lower bound. We do not require
    # the fewest cycles for these examples of the two schedules.
    high = [u for i in range(m) for u in (i, f[i], t[i])]
    high += [m, f[m], w, b, paid, z]
    for cycle in [high] + [[p[i], y[i], v[i]] for i in range(r)]:
        assert all(c[i][j] == (j in sources) for i, j in zip(cycle, cycle[1:]+cycle[:1]))
    for i, j in permutations(range(r), 2):
        assert c[y[i]][v[j]] == 1 and c[v[i]][p[j]] == 2

    x = s if matched else s | set(f[:-1])
    d = [row[:] for row in c]
    for a in x:
        for u in set(vs) - sources:
            if not any((a, j) in edges and c[u][j] == 0 for j in vs):
                d[a][u], d[u][a] = 0, 2
    deferred = set(f + p[:helpers])
    marks = {y[i] for i in selected}
    heads = {v[i] for i in selected}
    if matched:
        assert all(c[u][a] == 2 for u in heads for a in deferred)
    assert all(c[a][u] == 1 for a in x for u in marks)
    h = [int(i in sources) for i in vs]
    word = []
    level = 0

    def second(u, costs=d):
        return [2 - costs[j][u] for j in vs]

    def join(*rows):
        return list(map(max, zip(*rows)))

    def go(row, before=()):
        end = [level + a for a in row]
        assert all(h[i] <= end[i] for i in vs)
        while h != end:
            for u in vs:
                if h[u] == end[u] or any(vv == u and h[uu] < end[uu] for uu, vv in before):
                    continue
                h[u] += 1
                if all(0 <= h[i]-h[j] <= 1 for i, j in edges):
                    word.append(u)
                    break
                h[u] -= 1
            else:
                raise AssertionError('No legal move')

    def full(u):
        nonlocal level
        go(d[u])
        before = {(i, j) for i in marks for j in x if (i, u) in edges and (j, u) in edges}
        if matched:
            before.update((i, j) for i in deferred for j in heads if (i, u) in edges and (u, j) in edges)
        go(second(u), before)
        level += 1

    def finish():
        nonlocal level
        go([1]*n)
        level += 1

    for pos, i in enumerate(selected):
        if matched:
            full(y[pos] if pos < helpers else t[pos])
            go(d[p[i]])
        u, head = y[i], v[i]
        go(d[u])
        if matched:
            early = [a for a in sources if d[head][a] == 2 and not (a in deferred and c[a][u] == 1)]
            q = join(d[u], *(second(a) for a in early))
        else:
            go(d[head])
            q = join(d[head], *(second(g, c) for g in marks if c[p[i]][g] == 1))
        go(q)
        go(join(q, second(u)))
        go(join(q, second(head)))
        level += 1
        if not matched:
            full(t[pos])
    finish()
    for i in range(helpers + m, r):
        go(d[p[i]])
        full(y[i])
    finish()
    for u in t[:helpers] + [w, b] + v[:helpers] + v[helpers + m:] + [z]:
        full(u)
    finish()
    extra = [paid] if matched else [paid, f[-1]]
    for a in extra:
        go(d[a])
        level += 1
    go([0]*n)
    assert level == n - len(sources) + 3 - m + len(extra)
    prefix = sorted(sources, key=word[::-1].index)
    verify(prefix + word, n, level, edges)
    return n, level


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    for m in range(1, 6):
        for matched in (True, False):
            for seed in range(10):
                n, k = test(m, matched, seed)
            print(m, 'matched' if matched else 'unmatched', n, k, flush=True)
        for helpers in range(1, m + 1):
            for seed in range(10):
                n, k = test(m, True, seed, helpers)
            print(m, 'triangle separators', helpers, n, k, flush=True)

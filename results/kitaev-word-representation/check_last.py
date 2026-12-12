"""Check the last-predecessor construction and its joins with arbitrary tours."""

from collections import Counter
from itertools import combinations, islice, pairwise
from random import Random

from check_half import verify
from check_schedule import samples
from check_tours import reaches, semi_transitive


def check(n, edges, c, ne, omitted, tour, stats, colors=None):
    vs = range(n)
    s = sorted(set().union(*(ne[x] for x in omitted)))
    groups = {i: [] for i in s}
    sources = []
    for x in sorted(omitted):
        pred = [i for i in ne[x] if i < x]
        if pred:
            groups[max(pred)].append(x)
        else:
            sources.append(x)

    sinks = set()
    if colors is not None and {colors[i] for i in s} == {0, 1, 2}:
        sinks = {x for x in omitted if colors[x] == 2 and any(colors[a] == 1 for a in ne[x])}
    parent = {x: i for i in s for x in groups[i]}
    for i in s:
        g = groups[i]
        arcs = {(y, z) for x in omitted for y in g for z in g
                if y not in sinks and x != y and c[x][y] == c[y][x] == 1 and ne[x].isdisjoint(ne[y])
                and c[x][z] == 0 and x != z}
        if colors is not None:
            assert not arcs
        result = []
        while g:
            y = next((z for z in g if not any(b == z and a in g for a, b in arcs)), None)
            if y is None:
                stats['blocked'] += 1
                return
            g.remove(y)
            result.append(y)
        groups[i] = result
    # Each row for a tour letter or full visit consumes a level determined
    # by the proof. Rotate the tour after a largest-cost arc.
    cut, r = 0, 0
    if tour:
        steps = list(pairwise(tour + tour[:1]))
        arc = [c[z][y] + (z == y) for z, y in steps]
        r, w = sum(arc), max(arc)
        pos = arc.index(w) + 1
        tour = tour[pos:] + tour[:pos]
        if w == 1:
            cut = next((j for j, i in enumerate(s) if c[tour[-1]][i] < 2), len(s))
        stats['weight ' + str(w)] += 1
        stats['inside'] += 0 < cut < len(s)
        stats['after'] += cut == len(s)

    h = [int(i in sources) - (i in sinks) for i in vs]
    if sinks:
        stats['shifted'] += 1
    word = []

    def go(end, order=()):
        assert all(a <= b for a, b in zip(h, end))
        while h != end:
            for u in vs:
                if h[u] == end[u] or any(v == u and h[z] < end[z] for z, v in order):
                    continue
                h[u] += 1
                if all(0 <= h[i] - h[j] <= 1 for i, j in edges):
                    word.append(u)
                    break
                h[u] -= 1
            else:
                raise AssertionError('No legal increment')

    for j in range(len(s) + 1):
        if j == cut and tour:
            level = j
            for u, v in pairwise(tour + [None]):
                row = c[u][:]
                for x in omitted:
                    row[x] = min([2] + [c[u][a] + c[a][x] for a in ne[x]])
                    stats['raised'] += row[x] > c[u][x]
                go([level + a for a in row])
                if v is not None:
                    level += c[u][v]
            assert level == j + r - w
        if j == len(s):
            break
        i = s[j]
        level = j + (r if j >= cut else 0)
        go([level + a for a in c[i]])
        moving = sorted((omitted & ne[i]) - set(groups[i]),
                        key=lambda x: (x > i, -parent.get(x, -1), x))
        moving += groups[i][::-1]
        order = [(t, x) for t in tour if t in ne[i] for x in moving]
        go([level + 2 - c[z][i] for z in vs], order + list(pairwise(moving)))
        if sinks and j == 0:
            go([level + 1 + (z == i) for z in vs])
        for x in groups[i]:
            go([max(h[z], level + 2 - c[z][x]) for z in vs])

    k = len(s) + r + 1
    go([k - (x in sinks) for x in vs])
    if sinks:
        word.extend(sorted(sources, key=word.index, reverse=True))
    else:
        word = sorted(sources, key=word[::-1].index) + word
    verify(word, n, k, edges)
    stats['words'] += 1
    stats['same group'] += any(len(g) >= 2 for g in groups.values())
    stats['comparable'] += any(c[x][y] == 0 for x, y in combinations(sorted(omitted), 2))
    stats['disjoint'] += any(ne[x] and ne[y] and ne[x].isdisjoint(ne[y])
                             for x, y in combinations(omitted, 2))


def run(n):
    rng = Random(1451 + n)
    stats = Counter()
    vs = range(n)

    def data():
        for edges in islice(samples(n), None if n <= 5 else 100):
            yield edges, None
        for _ in range(170):
            colors = sorted(rng.randrange(3) for i in vs)
            p = rng.uniform(.13, .8)
            edges = {(x, y) for x, y in combinations(vs, 2)
                     if colors[x] < colors[y] and rng.random() < p}
            yield edges, colors

    for edges, colors in data():
        rel = reaches(n, edges)
        if not edges or not semi_transitive(edges, rel):
            continue
        ne = [set() for i in vs]
        for i, j in edges:
            ne[i].add(j)
            ne[j].add(i)
        c = [[0 if i == j or (i, j) in rel else
              2 if (j, i) in rel and (j, i) not in edges else 1
              for j in vs] for i in vs]
        for size in range(1, n):
            for group in combinations(vs, size):
                omitted = set(group)
                s = set().union(*(ne[x] for x in group))
                if not s or s & omitted:
                    continue
                tour = sorted(set(vs) - omitted - s)
                rng.shuffle(tour)
                if colors is not None:
                    used = {colors[i] for i in s}
                    if 1 in used and len(used) < 3:
                        continue
                check(n, edges, c, ne, omitted, tour, stats, colors)
    return stats


def conflict():
    # The two members of group 5 have opposite requirements.
    edges = {(0, 3), (3, 6), (1, 4), (4, 7), (5, 6), (5, 7), (2, 6), (0, 8)}
    vs = range(9)
    rel = reaches(9, edges)
    assert semi_transitive(edges, rel)
    ne = [{j for j in vs if (i, j) in edges or (j, i) in edges} for i in vs]
    c = [[0 if i == j or (i, j) in rel else
          2 if (j, i) in rel and (j, i) not in edges else 1
          for j in vs] for i in vs]
    stats = Counter()
    check(9, edges, c, ne, {0, 1, 6, 7}, [], stats)
    assert stats['blocked'] == 1
    check(9, edges, c, ne, {0, 1, 6, 7}, [], stats, [0]*3 + [1]*3 + [2]*3)
    assert stats['words'] == stats['shifted'] == 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    conflict()
    total = Counter()
    for n in range(2, 10):
        cnt = run(n)
        print(n, cnt, flush=True)
        total += cnt
    print('Total', total)

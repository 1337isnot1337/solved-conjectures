"""Check the two-sided gap construction by reading all letter pairs."""

from collections import Counter
from itertools import combinations, islice, pairwise
from random import Random

from check_half import verify
from check_last import check as earlier
from check_schedule import distances, samples
from check_tours import reaches, semi_transitive


def test(n, edges, sets, stats, rng, specified=None):
    rel = reaches(n, edges)
    if not edges or not semi_transitive(edges, rel):
        assert specified is None
        return
    vs = range(n)
    ne = [{j for j in vs if (i, j) in edges or (j, i) in edges} for i in vs]
    c = [[0 if i == j or (i, j) in rel else
          2 if (j, i) in rel and (j, i) not in edges else 1
          for j in vs] for i in vs]
    d = distances(n, edges)

    for omitted in sets:
        s = sorted(set().union(*(ne[x] for x in omitted)))
        if not s or omitted.intersection(s):
            continue
        tour = sorted(set(vs) - omitted - set(s))
        rng.shuffle(tour)
        cut, r = -1, 0
        if tour:
            costs = [c[i][j] + (i == j) for i, j in pairwise(tour + tour[:1])]
            r, w = sum(costs), max(costs)
            p = 1 + costs.index(w)
            tour = tour[p:] + tour[:p]
            cut = 0
            if w == 1:
                cut = next((p for p, j in enumerate(s) if c[tour[-1]][j] < 2), len(s))

        gaps = list(range(len(s) + 1))
        rng.shuffle(gaps)
        used, chosen = {}, {}
        for p in gaps:
            if p == cut:
                continue
            i = s[p-1] if p else None
            j = s[p] if p < len(s) else None
            free = sorted(omitted - used.keys())
            after = [x for x in free if (i, x) in rel and (j, x) not in rel]
            before = [u for u in free if (u, j) in rel and (u, i) not in rel]
            opts = [(x, u) for x in after + [None] for u in before + [None]
                    if (u, x) not in rel and (x is None or u != x)]
            if specified is None:
                x, u = rng.choice(opts[:-1] or opts)
            else:
                x, u = specified.get(p, (None, None))
                assert (x, u) in opts
            if x is not None:
                used[x] = 1
            if u is not None:
                used[u] = -1
            chosen[p] = x, u

        rest = omitted - used.keys()
        if specified is not None:
            assert not rest and not tour
            old = Counter()
            earlier(n, edges, c, ne, omitted, [], old)
            assert old['blocked'] == 1
            stats['earlier criterion failed'] += 1
        h, word = [0] * n, []

        def go(end, order=()):
            assert all(a <= b for a, b in zip(h, end))
            while h != end:
                for v in vs:
                    if h[v] == end[v] or any(b == v and h[a] < end[a] for a, b in order):
                        continue
                    h[v] += 1
                    if all(0 <= h[a] - h[b] <= 1 for a, b in edges):
                        word.append(v)
                        break
                    h[v] -= 1
                else:
                    raise AssertionError('No legal move')

        for p in range(len(s) + 1):
            level = p + (r if p >= cut else 0)
            if p == cut:
                a = p
                for t, v in pairwise(tour + [None]):
                    row = c[t][:]
                    for z in omitted:
                        row[z] = min([2] + [c[t][i] + c[i][z] for i in ne[z]])
                    go([a + b for b in row])
                    if v is not None:
                        a += c[t][v]
                assert a == level - w
            x, u = chosen.get(p, (None, None))
            if x is not None:
                go([max(h[z], level + 1 - d[z][x]) for z in vs])
                if u is not None:
                    stats['two moves in one gap'] += 1
            if p == len(s):
                break
            j = s[p]
            if u is not None:
                go([level + min(c[j][z], d[u][z]) for z in vs])
            go([level + b for b in c[j]])
            moving = sorted(omitted & ne[j], key=lambda z: (z > j, used.get(z, 0), z))
            order = [(t, z) for t in tour if t in ne[j] for z in moving]
            go([level + 2 - c[z][j] for z in vs], order + list(pairwise(moving)))

        k = len(s) + 1 + r
        go([k] * n)
        assert Counter(word) == {v: k for v in vs}
        for i, j in combinations(vs, 2):
            if i in rest and j in rest and (i, j) not in rel:
                continue
            alt = all(a != b for a, b in pairwise(v for v in word if v == i or v == j))
            assert alt == ((i, j) in edges), (edges, omitted, chosen, i, j, word)
        if any((i, j) not in rel for i, j in combinations(sorted(rest), 2)):
            # An easy realizer, not necessarily of minimum size.
            for x in sorted(rest):
                word += sorted(vs, key=lambda v: (c[v][x] != 0, v))
                k += 1
            stats['appended'] += 1
        verify(word, n, k, edges)
        stats['words'] += 1
        stats['all assigned'] += not rest
        stats['both sides'] += set(used.values()) == {-1, 1}
        stats['tour inserted'] += 0 < cut < len(s)
        stats['height at least four'] += any(
            (a, b) in edges and (b, e) in edges and (e, f) in edges
            for a, b, e, f in combinations(vs, 4))


def family(k, stats, rng):
    js = range(k)
    z, t = k, 3*k+1
    u = [k+1+j for j in js]
    s = [2*k+1+j for j in js]
    x = [t+1+j for j in js]
    edges = {(a, b) for j in js for a, b in
             [(j, u[j]), (z, u[j]), (u[j], s[j]), (t, x[j])]}
    edges |= {(a, b) for i in js for j in js if i != j
              for a, b in [(i, s[j]), (s[j], x[i])]}
    chosen = {k+1+j: (x[j] if j else None, u[j]) for j in js}
    chosen[2*k+2] = x[0], None
    test(4*k+2, edges, [set(u + x)], stats, rng, chosen)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    totals = Counter()
    rng = Random(145101)
    for k in range(3, 10):
        family(k, totals, rng)
    print('Family', totals, flush=True)
    for n in range(2, 11):
        counts = Counter()
        for edges in islice(samples(n), None if n <= 5 else 100):
            sets = (set(g) for b in range(1, n) for g in combinations(range(n), b))
            test(n, edges, sets, counts, rng)
        totals += counts
        print(n, counts, flush=True)
    print('Total', totals)

"""Direct word and obstruction checks for splice.md. Run with assertions."""

from collections import Counter
from itertools import combinations, pairwise
from random import Random

from check_fractional import cost, cuts
from check_half import verify
from check_tours import reaches, semi_transitive


def schedule(c, s, tours, stats):
    # Given even tours at half cost, reduce to pieces with no free join.
    while len(tours) > 1:
        pair = next(((a, b, u+v) for a, b in combinations(tours, 2)
                     for u in cuts(a) for v in cuts(b)
                     if 2*cost(c, u+v) <= len(u)+len(v)), None)
        if pair is None:
            break
        a, b, seq = pair
        tours.remove(a)
        tours.remove(b)
        tours.append(seq)

    slots = [[] for _ in range(len(s)+1)]
    prefix = []
    stats['multiple'] += len(tours) >= 2
    r = 0
    for tour in tours:
        r += cost(c, tour)
        q = max(cuts(tour), key=lambda p: c[p[-1]][p[0]])
        if c[q[-1]][q[0]] == 2:
            prefix.append(q)
            stats['two'] += 1
            continue
        slot = next((j for j, i in enumerate(s) if c[q[-1]][i] <= 1), len(s))
        row = slots[slot]
        h = next((j for j, b in enumerate(row) if c[q[-1]][b[0]] <= 1), len(row))
        stats['same slot'] += bool(row)
        row.insert(h, q)
    slots[0] = prefix + slots[0]
    return slots, r


def check(n, edges, xset, tours, stats, chains=None):
    vs = range(n)
    skipped = set().union(*(chains or []))
    rel = reaches(n, edges)
    if not semi_transitive(edges, rel):
        return
    ne = [{j for j in vs if (i, j) in edges or (j, i) in edges} for i in vs]
    c = [[0 if i == j or (i, j) in rel else
          2 if (j, i) in rel and i not in ne[j] else 1 for j in vs] for i in vs]
    s = sorted(set().union(*(ne[x] for x in xset)))
    rest = set(vs) - set(s) - xset
    assert rest == set().union(*tours) and not xset.intersection(s)
    parent = {x: max((v for v in ne[x] if v < x), default=-1) for x in xset}
    groups = {}
    for i in s:
        g = sorted(x for x in xset if parent[x] == i)
        arcs = {(a, b): z for a in g for b in g for z in sorted(xset)
                if z not in skipped and z != a and c[z][a] == c[a][z] == 1 and not ne[z] & ne[a]
                and (z, b) in rel}
        order = groups[i] = []
        while g:
            a = next((a for a in g if not any((b, a) in arcs for b in g)), None)
            if a is None:
                # Choose a shortest cycle by breadth first search.
                paths = [(a,) for a in g]
                while True:
                    path = next((p for p in paths if (p[-1], p[0]) in arcs), None)
                    if path:
                        break
                    paths = [p+(b,) for p in paths for b in g if (p[-1], b) in arcs and b not in p]
                    assert paths
                low, mid, tour = [], [], []
                for a, b in pairwise(path+path[:1]):
                    z = arcs[a, b]
                    t = next(t for t in s if (z, t) in rel and (t, b) in rel)
                    assert t < i
                    low.append(z)
                    mid.append(t)
                    tour.extend([z, t, b])
                assert len(set(tour+[i])) == 3*len(path)+1
                assert cost(c, tour) == len(path)
                assert not any((z, v) in rel or (v, z) in rel for z, v in combinations(low, 2))
                assert sum((z, a) in rel for z in low for a in path) == len(path)
                stats['obstructions'] += 1
                stats['longest'] = max(stats['longest'], len(path))
                assert chains is None
                pairs = [(a, b) for a, b in sorted(rel) if a in xset and b in xset]
                p = pairs[0]
                spare = xset - set(p)
                cover = [p] + [(x,) for x in sorted(spare)]
                check(n, edges, xset, tours, stats, cover)
                return
            g.remove(a)
            order.append(a)

    slots, r = schedule(c, s, tours, stats)
    h, word = [0]*n, []

    def go(goal, orders=()):
        assert all(a <= b for a, b in zip(h, goal))
        while h != goal:
            for u in vs:
                if h[u] == goal[u] or any(b == u and h[a] < goal[a] for a, b in orders):
                    continue
                h[u] += 1
                if all(0 <= h[a] - h[b] <= 1 for a, b in edges):
                    word.append(u)
                    break
                h[u] -= 1
            else:
                raise AssertionError("no legal move")

    sources = [x for x in xset if parent[x] == -1]
    go([int(z in sources) for z in vs])
    level = 0
    for j, row in enumerate(slots):
        for block in row:
            for a, b in pairwise(block+block[:1]):
                q = c[a][:]
                for x in xset:
                    q[x] = min([2] + [c[a][v]+c[v][x] for v in ne[x]])
                go([level+d for d in q])
                level += c[a][b]
        if j == len(s):
            break
        i = s[j]
        go([level+d for d in c[i]])
        moving = sorted((xset & ne[i]) - set(groups[i]), key=lambda x: (x > i, -parent[x], x))
        moving += groups[i][::-1]
        go([level+2-c[z][i] for z in vs],
           list(pairwise(moving)) + [(t, x) for t in rest & ne[i] for x in moving])
        for x in groups[i]:
            go([max(h[z], level+2-c[z][x]) for z in vs])
        level += 1
    k = level+1
    assert k == len(s)+r+1 and r <= (len(rest)+1)//2
    go([k]*n)
    word[:len(sources)] = sorted(sources, key=word[::-1].index)
    for chain in (chains or []):
        orders = [(u, v) for v in chain for u in xset
                  if u != v and c[u][v] == c[v][u] == 1]
        k += 1
        go([k]*n, orders)
        stats['extra orders'] += 1
    verify(word, n, k, edges)
    stats['words'] += 1
    stats['surplus >= 3'] += len(xset) - len(s) >= 3


def run():
    rng = Random(1451226)
    stats = Counter()
    for a, b, p in [(5, 2, 2), (6, 3, 3), (4, 4, 3), (6, 4, 1)]:
        n = a+b+2*p
        for _ in range(800):
            perm = rng.sample(range(n), n)
            xs, ss, ts = perm[:a], perm[a:a+b], perm[a+b:]
            tours = [tuple(sorted(ts[j:j+2])) for j in range(0, len(ts), 2)]
            edges = set(tours)
            for s in ss:
                edges.add(tuple(sorted((s, rng.choice(xs)))))
                for v in xs+ts:
                    if rng.random() < .27:
                        edges.add(tuple(sorted((s, v))))
            check(n, edges, set(xs), tours, stats)
    # Odd remainders with a single graph cycle in the cheaper direction.
    for k in [3, 5, 7, 9]:
        for _ in range(80):
            perm = rng.sample(range(7+k), 7+k)
            xs, ss, ts = perm[:5], perm[5:7], perm[7:]
            edges = {tuple(sorted((s, rng.choice(xs)))) for s in ss}
            edges.update(tuple(sorted((s, x))) for s in ss for x in xs+ts if rng.random() < .24)
            cycle = list(pairwise(ts+ts[:1]))
            edges.update(tuple(sorted(e)) for e in cycle)
            if sum(a > b for a, b in cycle) > k//2:
                ts.reverse()
            check(7+k, edges, set(xs), [tuple(ts)], stats)
    # Extra common neighbors suppress all chords of the requirement cycle.
    for k in range(2, 11):
        xs = set(range(k)) | set(range(2*k+1, 3*k+1))
        edges = {(i, i+k) for i in range(k)}
        edges |= {(i+k, 2*k+1+(i+1) % k) for i in range(k)}
        edges |= {(2*k, 2*k+1+i) for i in range(k)}
        edges = {(a+k, b+k) for a, b in edges}
        edges |= {(j, k+i) for i in range(k) for j in range(k) if i not in (j, (j-1) % k)}
        edges |= {(j, 3*k+1+j) for j in range(k)}
        check(4*k+1, edges, {x+k for x in xs}, [], stats)
        assert stats['longest'] >= k
    print(stats)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    run()

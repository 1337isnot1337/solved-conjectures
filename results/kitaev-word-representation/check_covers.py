"""Direct word checks for the triangle-free theorem in covers.md."""

from collections import Counter
from itertools import combinations, pairwise, permutations

from scipy.optimize import linear_sum_assignment

from check_half import bipartite, verify
from check_schedule import samples
from check_tours import check as tour_word, reaches


def assignment(vs, cost):
    matrix = [[cost(i, j) for j in vs] for i in vs]
    _, succ = linear_sum_assignment(matrix)
    return {i: vs[j] for i, j in zip(vs, succ)}


def joins(b, cost):
    # Merge whenever a swap is free. The proof only needs this local property.
    succ = assignment(b, cost)
    r = sum(cost(x, y) for x, y in succ.items())
    cycles = []
    while succ:
        first = next(iter(succ))
        cycle = [first]
        while (x := succ.pop(cycle[-1])) != first:
            cycle.append(x)
        cycles.append(cycle)

    def delta(x, u, y, v):
        return cost(x, v) + cost(y, u) - cost(x, u) - cost(y, v)

    def merge():
        for i, j in combinations(range(len(cycles)), 2):
            p, q = cycles[i], cycles[j]
            for a, u in enumerate(p):
                for f, v in enumerate(q):
                    if delta(p[a-1], u, q[f-1], v) == 0:
                        cycles[i] = p[a:] + p[:a] + q[f:] + q[:f]
                        cycles.pop(j)
                        return True
        return False

    while merge():
        pass
    t = len(cycles)
    if t >= 2:
        assert len(b) - r >= 2*t
    blocks = [cycles[0]]
    for cycle in cycles[1:]:
        prev = blocks[-1]
        a = next(i for i, y in enumerate(cycle)
                 if delta(prev[-1], prev[0], cycle[i-1], y) <= 1)
        blocks.append(cycle[a:] + cycle[:a])

    def weight(p):
        return sum(cost(x, y) for x, y in pairwise(p + p[:1]))

    order = min((sum(blocks, []), sum(blocks[::-1], [])), key=weight)
    assert weight(order) <= r + ((t+1)//2 if t > 1 else 0)
    pos = max(range(len(b)), key=lambda i: cost(order[i-1], order[i]))
    return order[pos:] + order[:pos], r, t


def two_edges(b, edges, rel):
    for (i, j), (x, y) in combinations(sorted(edges), 2):
        if len({i, j, x, y}) < 4:
            continue
        if (x, j) in rel:
            i, j, x, y = x, y, i, j
        if (x, j) in rel:
            continue
        blocks = [[i, j], [x, y]] + [[z] for z in b if z not in (i, j, x, y)]
        order = []
        while blocks:
            ready = next(g for g in blocks if not any(
                (v, w) in rel for f in blocks if f != g for v in f for w in g))
            order.extend(ready)
            blocks.remove(ready)
        return order
    assert not any((i, j) in edges and (j, k) in edges for i, j, k in combinations(b, 3)) or \
        any(all(z in e for e in edges) for z in b)
    return None


def reorient(n, edges, perm, cost):
    # Dual distances and the source shift from assignment.md.
    t = [0] * n
    for _ in range(n):
        for x, u in perm.items():
            for v in range(n):
                t[v] = min(t[v], t[u] + cost(x, v) - cost(x, u))
    a = [x for x, u in perm.items() if t[x] + cost(x, u) - t[u] == 1]
    assert len(a) == sum(cost(x, y) for x, y in perm.items())
    shift = [min(t[u] + (cost(u, x) if x != u else 0) for u in a) for x in range(n)]
    arcs = {(x, y) if shift[x] == shift[y] else (y, x) for x, y in edges}
    assert not set(a).intersection(y for x, y in arcs)
    left = set(range(n))
    ids = {}
    while left:
        u = min(left - {y for x, y in arcs if x in left})
        ids[u] = len(ids)
        left.remove(u)
    return {(ids[x], ids[y]) for x, y in arcs}


def test(n, edges, stats, forced=0, minimum=0):
    vs = range(n)
    rel = reaches(n, edges)
    # Use the Hasse diagram of the sampled order.
    edges = {(x, y) for x, y in edges if not any(
        (x, z) in rel and (z, y) in rel for z in range(x+1, y))}
    b = sorted({y for x, y in edges})
    a = set(vs) - set(b)
    assert len(a) >= minimum
    if not any(x in b for x, y in edges):
        bipartite(n, edges, a, b)
        stats['bipartite'] += 1
        return

    def cost(x, y):
        return 0 if (x, y) in rel else 2 if (y, x) in rel else 1

    def original(x, y):
        return 1 if (y, x) in edges else cost(x, y)

    perm = assignment(vs, original)
    q = sum(original(x, y) for x, y in perm.items())
    if q > len(a):
        stats['source shifts'] += 1
        return test(n, reorient(n, edges, perm, original), stats, forced, q)
    assert q == len(a)
    order, r, t = joins(b, cost)
    assert r <= q
    if forced:
        assert r == 2*forced and t == forced
    stats['cycles ' + str(t)] += 1
    d = [[0 if x == y else original(x, y) for y in vs] for x in vs]
    for x in a:
        for y in b:
            if not any((x, z) in edges and d[y][z] == 0 for z in b):
                d[x][y], d[y][x] = 0, 2

    def route(order):
        h = [int(x in a) for x in vs]
        word = []

        def go(end):
            assert all(v <= w for v, w in zip(h, end))
            while h != end:
                for z in vs:
                    if h[z] < end[z]:
                        h[z] += 1
                        if all(0 <= h[u] - h[v] <= 1 for u, v in edges):
                            word.append(z)
                            break
                        h[z] -= 1
                else:
                    raise AssertionError('No legal increment')

        level = 0
        for i, z in enumerate(order):
            if i:
                level += cost(order[i-1], z)
            go([level + x for x in d[z]])
            end = h[:]
            for w in b:
                if (w, z) in rel:
                    end = [max(end[x], level + 2 - d[x][w]) for x in vs]
            go(end)
        k = level + 2
        go([k] * n)
        verify(sorted(a, key=word[::-1].index) + word, n, k, edges)
        stats['words'] += 1
        stats['within half'] += k <= n//2
        return k

    if r == len(b):
        # With one comparison consecutive, a linear extension costs at most b.
        x, y = min(e for e in edges if e[0] in b)
        pre = [i for i in b if i != x and (i, y) in rel]
        order = pre + [x, y] + [i for i in b if i not in pre + [x, y]]
    k = route(order)
    if len(b) - r >= 2:
        assert k <= n//2
        stats['main estimate'] += 1
    if len(b) - r == 1:
        second = two_edges(b, {(x, y) for x, y in edges if x in b}, rel)
        if second:
            k = route(second)
            assert k <= len(b) - 1
            stats['two edges'] += 1
        elif k > n//2:
            # Independently try the original tour construction in the small
            # three-color cases instead of assuming it attains the bound.
            stats['three colors'] += 1
            for tail in permutations(range(1, n)):
                if sum(original(i, j) for i, j in pairwise((0,) + tail + (0,))) <= n//2:
                    assert tour_word(n, edges, rel, [0, *tail]) <= n//2
                    stats['three colors by tour'] += 1
                    return
            return
    assert k <= n//2
    return k


def grouped(t):
    # Two three-element chains per group, plus comparisons between groups.
    m = 2*t
    edges = {(i, i+m) for i in range(3*m)}
    edges |= {(m+i, 3*m+j) for i in range(m) for j in range(m) if i//2 != j//2}
    return 4*m, edges


def shift(t):
    # Direct the shift graph upwards, then flip the initial ideal on the left.
    mid = t//2
    pairs = sorted(combinations(range(t), 2), key=lambda p: (p[1] < mid, p))
    ids = {p: i for i, p in enumerate(pairs)}
    edges = {tuple(sorted((ids[i, j], ids[j, k]))) for i, j, k in combinations(range(t), 3)}
    return len(pairs), edges


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    stats = Counter()
    for t in range(2, 8):
        print('groups', t, test(*grouped(t), stats, forced=t), flush=True)
    for t in (9, 10, 11, 12, 17):
        k = test(*shift(t), stats)
        assert k <= len(list(combinations(range(t), 2)))//2
        print('shift', t, k, flush=True)
    print('special', stats, flush=True)
    for n in range(4, 11):
        part = Counter()
        for edges in samples(n):
            test(n, edges, part)
        stats += part
        print(n, part, flush=True)
    assert stats['three colors'] == stats['three colors by tour']
    assert stats['bipartite'] + stats['cycles 1'] + sum(stats[f'cycles {i}'] for i in range(2, 8)) == 7099
    print('total', stats)

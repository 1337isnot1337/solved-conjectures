"""Construct tours and check every projection for fractional.md. Run with assertions."""
from collections import Counter
from itertools import combinations, islice, pairwise, permutations, product

from check_half import verify
from check_schedule import samples
from check_tours import reaches, semi_transitive

counts = Counter()


def cost(c, tour):
    return sum(c[u][v] for u, v in pairwise(tour + tour[:1]))


def cuts(tour):
    return [tour[i:] + tour[:i] for i in range(len(tour))]


def join(c, *tours):
    for blocks in product(*map(cuts, tours)):
        for order in (blocks, blocks[::-1]):
            seq = sum(order, ())
            if cost(c, seq) <= len(seq) // 2:
                return seq
    return None


def change(c, cycle, pairs, adj):
    x, y, u = next((x, y, u) for e in pairs for x, y in permutations(e)
                   for u in cycle if u in adj[x])
    p = cycle[cycle.index(u) - 1]
    vertices = range(len(c))
    d = [[c[p][v] + c[v][w] - c[p][w] for w in vertices] for v in vertices]
    assert all(d[y][z] == 1 and d[z][p] == 2 for z in adj[y])
    m = [[d[v][w] + (v == p) - (w == p) for w in vertices] for v in vertices]
    for v in vertices:
        if v != y:
            above = any(m[z][v] == 0 for z in adj[y])
            m[y][v] = int(not above)
            m[v][y] = 2 - (v in adj[y]) - m[y][v]
    for v, w in product(vertices, repeat=2):
        assert m[v][w] >= 0
        assert m[v][w] + m[w][v] == (0 if v == w else 2 - (v in adj[w]))
        assert all(m[v][w] <= m[v][z] + m[z][w] for z in vertices)
    new = (y, x) + next(t for t in cuts(cycle) if t[0] == u)
    assert cost(m, new) <= len(new) // 2
    counts['changes'] += 1
    counts['nonleaf'] += len(adj[y]) > 1
    return m, new


def build(c, cycles, adj):
    odd = [min((t, t[::-1]), key=lambda u: cost(c, u)) for t in cycles if len(t) > 2]
    pairs = [t for t in cycles if len(t) == 2]
    while len(odd) >= 3:
        t = join(c, *odd[-3:])
        assert t
        odd[-3:] = [t]
        counts['triples'] += 1
    cycle = join(c, *odd) if odd else pairs.pop()
    assert cycle
    while pairs:
        t = next((b for e in pairs if (b := join(c, cycle, e))), None)
        if not t:
            for e, f in combinations(pairs, 2):
                for a, b in product(cuts(e), cuts(f)):
                    if cost(c, a+b) <= 2 and (t := join(c, cycle, a+b)):
                        break
                if t:
                    break
            if t:
                counts['two_pairs'] += 1
        if not t:
            assert len(cycle) % 2
            c, t = change(c, cycle, pairs, adj)
        cycle = t
        pairs = [e for e in pairs if e[0] not in cycle]
    return c, cycle


def test(n, edges, cycles=None):
    reach = reaches(n, edges)
    if not semi_transitive(edges, reach):
        assert cycles is None
        return
    vertices = range(n)
    adj = [{w for w in vertices if (v, w) in edges or (w, v) in edges} for v in vertices]
    seen = {0}
    for _ in vertices:
        seen |= set().union(*(adj[v] for v in seen))
    if len(seen) < n:
        assert cycles is None
        return
    if cycles is None:
        # A perfect matching between two copies, using augmenting paths.
        mate = {}

        def extend(v, used):
            for w in sorted(adj[v]):
                if w not in used:
                    used.add(w)
                    if w not in mate or extend(mate[w], used):
                        mate[w] = v
                        return True
            return False

        if not all(extend(v, set()) for v in vertices):
            return
        cycles = []
        while mate:
            t = ()
            v = min(mate)
            while v in mate:
                t += (v,)
                v = mate.pop(v)
            cycles.extend([t] if len(t) % 2 else list(zip(t[::2], t[1::2])))
    assert sorted(sum(cycles, ())) == list(vertices)
    assert all(v in adj[u] for t in cycles for u, v in pairwise(t + t[:1]))
    c = [[0 if u == v or (u, v) in reach else
          2 if (v, u) in reach and v not in adj[u] else 1 for v in vertices] for u in vertices]
    c, order = build(c, cycles, adj)
    row = c[order[0]][:]
    word, k = [], 0
    for u, v in pairwise(order + order[:1]):
        k += c[u][v]
        goal = [k+x for x in c[v]]
        assert all(x <= y for x, y in zip(row, goal))
        while row != goal:
            z = next(z for z in vertices if row[z] < goal[z] and
                     all(w == z or row[z] - row[w] < c[w][z] for w in vertices))
            row[z] += 1
            word.append(z)
    assert 0 < k <= n // 2
    verify(word, n, k, edges)
    counts['words'] += 1


if __name__ == '__main__':
    for n in range(4, 12):
        for edges in islice(samples(n), 1024 if n <= 5 else 400):
            test(n, edges)
    print('Forward graphs', counts)
    counts.clear()
    for a in range(1, 7):
        for b in range(1, 7):
            low = range(a)
            mid = a
            high = range(a+1, 2*a+1)
            y = range(2*a+1, 2*a+b+1)
            x = range(2*a+b+1, 2*a+2*b+1)
            c = (mid,) + sum(tuple(zip(high, low)), ())
            edges = (set(product(low, high)) | set(product(low, [mid])) |
                     set(product([mid], high)) | set(product([mid], x)) | set(product(y, x)))
            test(2*a+2*b+1, edges, [c] + list(zip(x, y)))
    assert counts['changes'] >= 36 and counts['nonleaf'] >= 30
    print('Attached pairs', counts)
    counts.clear()
    for m in range(3, 12):
        cycles = [tuple(range(i, i+3)) for i in range(0, 3*m, 3)]
        edges = set().union(*(set(combinations(t, 2)) for t in cycles))
        edges.update((i-1, i) for i in range(3, 3*m, 3))
        test(3*m, edges, cycles)
    print('Linked triangles', counts)

"""Finite checks for the cut count and exchange lemmas, Python 3.10 or later."""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def bit(i):
    return 1 << i


def members(s):
    while s:
        low = s & -s
        yield low.bit_length() - 1
        s -= low


def subsets(s):
    x = s
    while x:
        yield x
        x = (x - 1) & s
    yield 0


def all_edges(n):
    """Generate labelled loopless 4-regular edge multisets in vertex order."""
    rem = [4] * n

    def generate(u, v, es):
        if u == n:
            yield es
        elif not rem[u]:
            yield from generate(u + 1, u + 2, es)
        elif v < n:
            for copies in range(min(rem[u], rem[v]) + 1):
                rem[u] -= copies
                rem[v] -= copies
                yield from generate(u, v + 1, es + [(u, v)] * copies)
                rem[u] += copies
                rem[v] += copies

    yield from generate(0, 1, [])


def matchings(s):
    if not s:
        yield []
        return
    u = next(members(s))
    for v in members(s ^ bit(u)):
        pair = bit(u) | bit(v)
        for rest in matchings(s ^ pair):
            yield [pair] + rest


def components(edges, s):
    blocks = [bit(i) for i in members(s)]
    for u, v in edges:
        mask = bit(u) | bit(v)
        if mask & s != mask:
            continue
        joined = [c for c in blocks if c & mask]
        if len(joined) == 2:
            blocks = [c for c in blocks if not (c & mask)] + [sum(joined)]
    return blocks


def odds(n, edges):
    """Independently count odd orientations by directing non-tree edges freely."""
    reached = {0}
    tree = []
    outside = []
    todo = list(edges)
    while len(reached) < n:
        for i, (u, v) in enumerate(todo):
            if (u in reached) != (v in reached):
                parent, child = (u, v) if u in reached else (v, u)
                tree.append((parent, child))
                reached.add(child)
                todo.pop(i)
                break
        else:
            raise AssertionError('disconnected graph')
    outside.extend(todo)
    count = Counter()
    for s in range(bit(len(outside))):
        degrees = [0] * n
        for i, (u, v) in enumerate(outside):
            degrees[u if s & bit(i) else v] += 1
        for a, b in reversed(tree):
            degrees[a if degrees[b] % 2 else b] += 1
        assert set(degrees) <= {1, 3}
        count[sum(bit(i) for i, d in enumerate(degrees) if d == 3)] += 1
    return count


def moment(x, y, edges):
    rows, cols = components(edges, x), components(edges, y)
    a = sum(bit(i) for i, r in enumerate(rows) if r.bit_count() % 2)
    b = sum(bit(i) for i, c in enumerate(cols) if c.bit_count() % 2)
    matrix = [0] * len(rows)
    d = 0
    for u, v in edges:
        if bool(x & bit(u)) == bool(x & bit(v)):
            continue
        d += 1
        if not x & bit(u):
            u, v = v, u
        i = next(i for i, r in enumerate(rows) if r & bit(u))
        j = next(j for j, c in enumerate(cols) if c & bit(v))
        matrix[i] ^= bit(j)
    assert d % 2 == 0
    # Enumerate the tiny binary solution space of Av=a and test the
    # second consistency condition by constancy of b.v on that space.
    sols = []
    for v in range(bit(len(cols))):
        image = sum(bit(i) for i, r in enumerate(matrix) if (r & v).bit_count() % 2)
        if image == a:
            sols.append(v)
    phases = {(-1) ** (v & b).bit_count() for v in sols}
    if len(phases) != 1:
        return Fraction(0)
    # The number of solutions is 2^(number of columns - rank).
    return Fraction(phases.pop() * len(sols) * bit(len(rows)), bit(1 + d // 2))


def verify(n, edges, stats):
    all_v = bit(n) - 1
    ds = {x: sum(bool(bit(i) & x) != bool(bit(j) & x) for i, j in edges)
          for x in range(1, all_v)}
    conn = min(ds.values())
    if not conn:
        return
    count = odds(n, edges)
    assert count.total() == bit(n + 1)
    stats['graphs'] += 1
    moments = {}
    for x in subsets(all_v):
        if x.bit_count() % 2:
            continue
        actual = sum(w * (-1) ** (x.bit_count() // 2 + (x & p).bit_count())
                     for p, w in count.items())
        value = moment(x, all_v ^ x, edges)
        assert actual == value * count.total()
        moments[x] = value
        stats['even subsets'] += 1
        if value < 0:
            stats['negative terms'] += 1
            if conn >= 4:
                assert value >= Fraction(-1, 4)
    for pairs in matchings(all_v):
        compatible = sum(w for p, w in count.items()
                         if all((p & pair).bit_count() == 1 for pair in pairs))
        unions = [sum(choice) for j in range(len(pairs) + 1)
                  for choice in combinations(pairs, j)]
        predicted = sum(moments[u] for u in unions) * bit(n // 2 + 1)
        assert compatible == predicted
        stats['prescribed matchings'] += 1
        if not compatible:
            stats['incompatible matchings'] += 1
        if conn >= 4:
            stats['4-edge-connected matchings'] += 1
            neg = sum(moments[u] < 0 for u in unions)
            if neg <= 6 or (neg <= 12 and all(d > 4 or x.bit_count() in (1, n-1)
                                               for x, d in ds.items())):
                assert compatible
    if conn < 4:
        return
    strong = 0
    for p in count:
        if any(2 * (2 * (x & p).bit_count() - x.bit_count()) == d
               for x, d in ds.items()):
            continue
        strong += 1
        neighbours = {i: sum(bit(j) for j in members(all_v ^ p)
                             if p ^ bit(i) ^ bit(j) in count) for i in members(p)}
        for r in subsets(p):
            if not r:
                continue
            nbr = 0
            for i in members(r):
                nbr |= neighbours[i]
            assert nbr.bit_count() >= r.bit_count() + (r != p)
            for other in count:
                if not r & other:
                    assert (nbr & other).bit_count() >= r.bit_count()
        stats['strong bisections'] += 1
    assert strong
    return moments


def doubled_cycle():
    # Each adjacency occurs twice. Test the moment-free obstruction independently.
    n = 20
    edges = [(i, (i + 1) % n) for i in range(n)]
    arcs = edges + [(i, j) if i % 2 == 0 else (j, i) for i, j in edges]
    m = [(0, 4), (11, 17), (1, 18), (19, 2), (3, 6),
         (5, 8), (7, 10), (9, 12), (13, 16), (15, 14)]
    mate = {i: j for a, b in m for i, j in [(a, b), (b, a)]}
    assert sorted(mate) == list(range(n))
    assert [(a, b) for a, b in m if (a - b) % 2 == 0] == m[:2]

    def adj(i):
        return {(i - 1) % n, (i + 1) % n}

    def out(x):
        return sum(i in x and j not in x for i, j in arcs)
    for i in range(0, n, 2):
        assert out(adj(i) | {i}) == 1
        assert all((i, j) in arcs[n:] for j in adj(i))
    assert not any(adj(a).intersection(m[1]) for a in m[0])
    assert [(a, b, mate[b], c) for a in m[0] for b in adj(a) for c in m[1]
            if c in adj(mate[b])] == [(0, 1, 18, 17)]
    assert out({18, 19, 0}) == 3
    # Construct another bisection by bipartition of two matchings.
    sign = {}
    for i in range(n):
        if i not in sign:
            sign[i] = 1
            todo = [i]
            while todo:
                v = todo.pop()
                for w in (mate[v], v ^ 1):
                    if w not in sign:
                        sign[w] = -sign[v]
                        todo.append(w)
                    assert sign[w] == -sign[v]
    for i in range(n):
        s = 0
        for j in range(n):
            s += sign[(i + j) % n]
            assert abs(s) <= 2
        assert s == 0
    print('doubled 20-cycle passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n in (2, 4, 6):
        stats = Counter()
        for edges in all_edges(n):
            verify(n, edges, stats)
        print(n, dict(sorted(stats.items())), flush=True)
    stats = Counter()
    table = verify(8, [(i, j) for i in range(4) for j in range(4, 8)], stats)
    assert table[15] == Fraction(-1, 4)
    print('K4,4', dict(sorted(stats.items())), flush=True)
    doubled_cycle()

#!/usr/bin/env python3
"""Small independent linkage, fan and exchange checks for FAN-COVERS-EG07.md."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def bits(mask):
    while mask:
        x = mask & -mask
        yield x
        mask ^= x


def graph(n, edges):
    adj = {1 << i: 0 for i in range(n)}
    for x, y in edges:
        adj[1 << x] |= 1 << y
        adj[1 << y] |= 1 << x
    return adj


def explicit_options(adj, terminals):
    """Enumerate the vertex sets of paths and of three disjoint arms per start."""
    paths, fans = {}, {}
    for w in adj:
        if w & terminals:
            continue
        reach = {(w, w)}
        todo = list(reach)
        paths[w] = set()
        for x, used in todo:
            if x & terminals:
                paths[w].add(used)
                continue
            for y in bits(adj[x] & ~used):
                step = y, used | y
                if step not in reach:
                    reach.add(step)
                    todo.append(step)
        fans[w] = {a | b | c for a, b, c in combinations(paths[w], 3)
                   if a & b == a & c == b & c == w}
    return paths, fans


def disjoint(starts, options):
    states = {0: 0}
    for w in bits(starts):
        for used, size in list(states.items()):
            for mask in options[w]:
                if not used & mask:
                    states[used | mask] = max(states.get(used | mask, 0), size + 1)
    return max(states.values())


def inspect(adj, terminals, counts):
    paths, fans = explicit_options(adj, terminals)
    possible = sum(w for w in fans if fans[w])
    counts["graphs"] += 1
    if not possible:
        return
    full = sum(adj)
    delta = max(m.bit_count() for m in adj.values())

    def boundary(y):
        return sum(v for v in bits(y) if v & terminals or adj[v] & ~y)

    rank = [boundary(y).bit_count() for y in range(full + 1)]
    close = list(range(full + 1))
    for x in range(full - 1, -1, -1):
        for v in bits(full ^ x):
            y = x | v
            if rank[y] < rank[x]:
                rank[x], close[x] = rank[y], close[y]
            elif rank[y] == rank[x]:
                close[x] |= close[y]
        assert boundary(close[x]).bit_count() == rank[x]

    centres = possible
    while centres:
        counts["centre sets"] += 1
        q = disjoint(centres, paths)
        nu = disjoint(centres, fans)
        assert rank[centres] == q <= 6 * delta * nu
        a = 0
        while True:
            w = next((v for v in bits(centres & ~close[a])
                      if rank[a | adj[v]] >= rank[a] + 3), None)
            if w is None:
                break
            a |= w
            for _ in range(2):
                a |= next(v for v in bits(adj[w]) if rank[a | v] > rank[a])
        assert rank[a] == a.bit_count() <= 3 * nu
        r, b = close[a], a
        z = boundary(r)
        reps = {}
        for v in bits(full ^ r):
            if adj[v] & r:
                reps[close[a | v]] = v
        touched = 0
        for t, v in reps.items():
            gates = boundary(t)
            lost = z & ~gates
            assert not lost & touched
            touched |= lost
            assert (gates & ~r).bit_count() == 1 + lost.bit_count()
            counts["lost " + str(lost.bit_count())] += 1
            b |= v
            for x in bits(gates & ~r):
                out = adj[x] & ~t
                b |= out if lost else out & -out
        for w in bits(centres & ~r):
            if close[a | w] in reps:
                continue
            y = close[a | adj[w]]
            active = [t for t, v in reps.items() if v & y]
            assert rank[y] == rank[a] + 2 and active
            if len(active) == 1:
                t, = active
                u = y & ~t
                exits = boundary(t) & ~r
                assert any(adj[x] & u for x in bits(exits))
                if not z & ~boundary(t):
                    counts["arbitrary exit"] += 1
                    assert not adj[exits] & ~y
                else:
                    counts["all exits"] += 1
            else:
                counts["multiple classes"] += 1
        assert rank[b] <= 2 * delta * rank[a] and not centres & ~close[b]
        centres = (centres - 1) & possible


def test_fans():
    counts = Counter()
    for n in range(4, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            adj = graph(n, (pair for i, pair in enumerate(pairs) if mask >> i & 1))
            for s in range(3, n):
                inspect(adj, (1 << s) - 1, counts)
    rng = Random(296)
    for n in range(8, 12):
        for _ in range(150):
            adj = graph(n, (e for e in combinations(range(n), 2) if rng.randrange(3) == 0))
            inspect(adj, (1 << (n - 4)) - 1, counts)
    # Both final cases with just one adjacent class. In the first case
    # the unique new boundary vertex has three interchangeable exits.
    inspect(graph(8, [(0, 1), (0, 2), (0, 3), (1, 6), (4, 6), (5, 6),
                      (4, 7), (5, 7), (6, 7)]), 62, counts)
    inspect(graph(9, [(0, 1), (0, 2), (0, 6), (0, 7), (4, 8), (5, 8),
                      (6, 8)] + list(product([6, 7], [3, 4, 5]))), 62, counts)
    assert counts["arbitrary exit"] and counts["all exits"] and counts["multiple classes"]
    print("Fan checks", dict(sorted(counts.items())), flush=True)


def one_cycle(word):
    """Contract selected chords and follow retained segments."""
    adj = {x: [] for x in word}
    for i in range(1, len(word), 2):
        a, b = word[i], word[(i + 1) % len(word)]
        adj[a].append(b)
        adj[b].append(a)
    v = word[0]
    seen = {v}
    for _ in range(len(adj) - 1):
        v = next((u for u in adj[v] if u not in seen), None)
        if v is None:
            return False
        seen.add(v)
    return word[0] in adj[v]


def selections(n):
    """Every even nonempty edge set using the last column of K(3,n)."""
    for cols in product([()] + list(combinations(range(3), 2)), repeat=n):
        if not cols[-1]:
            continue
        rows = [[j for j in range(n) if i in cols[j]] for i in range(3)]
        if all(len(row) % 2 == 0 for row in rows):
            yield rows, cols


def exchange(order, use):
    rows, cols = use
    word = [(i, j) for i, row in enumerate(rows)
            for j in sorted(row, key=order[i].__getitem__)]
    word.extend((i, j) for j, col in enumerate(cols)
                for i in sorted(col, key=order[j + 3].__getitem__))
    return one_cycle(word)


def extend(order):
    def insert(row):
        return [tuple(x + (x >= i) for x in row) + (i,) for i in range(len(row) + 1)]
    for a, b, c, col in product(*map(insert, order[:3]), permutations(range(3))):
        yield (a, b, c) + order[3:] + (col,)


def test_orders():
    # Retaining a new trace cannot prevent an exchange that omits it.
    survivors = [((), (), ())]
    for n in range(1, 6):
        uses = sorted(selections(n), key=lambda use: sum(map(len, use[0])))
        total = len(survivors) * n ** 3 * 6
        survivors = [order for old in survivors for order in extend(old)
                     if not any(exchange(order, use) for use in uses)]
        print(f"K(3,{n}): {len(survivors)} of {total} extensions survive", flush=True)
    assert not survivors


if __name__ == "__main__":
    test_fans()
    test_orders()

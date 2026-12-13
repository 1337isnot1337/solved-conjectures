"""Check reverse restorations, then verify the resulting words for sharp.md."""
from collections import Counter
from itertools import combinations, pairwise, product
from random import Random

from check_ceiling import (consolidate, matching, nonempty_subsets, off_path,
                           paths, reduce, trees, two)
from check_components import admissible
from check_fractional import build, cost, cuts, join
from check_half import verify
from check_splice import check as splice
from check_tours import reaches, semi_transitive


def neighbors(adj, a):
    return set().union(*(adj[x] for x in a))


def interpolate(c, row, targets, a=(), t=()):
    """Realize a route, respecting the special order at full visits."""
    letters = range(len(c))
    word = sorted(a)
    for goal, full in targets:
        assert all(x <= y for x, y in zip(row, goal))
        while row != goal:
            need = {v for v in letters if row[v] < goal[v]}
            v = next(v for v in sorted(need)
                     if not (full and v in a and need.intersection(t))
                     and all(v == w or row[v]-row[w] < c[w][v] for w in letters))
            row[v] += 1
            word.append(v)
    if a:
        word[:len(a)] = sorted(a, key=lambda v: word[::-1].index(v))
    return word


def finish(c, adj, edges, tours):
    d, seq = build(c, tours, adj)
    n = len(c)
    assert sorted(seq) == list(range(n))
    level, targets = 0, []
    for u, v in pairwise(seq + seq[:1]):
        level += d[u][v]
        targets.append(([level+x for x in d[v]], False))
    assert 0 < level <= n//2
    verify(interpolate(d, d[seq[0]][:], targets), n, level, edges)


def omit(c, adj, edges, a, tours):
    """Check the omission budget and implement the open list on its complement."""
    letters = range(len(c))
    s = neighbors(adj, a)
    t = set(letters)-a-s
    sigma = len(a)-len(s)
    assert admissible(c, sorted(a)) and not a & s and len(s) >= 2
    assert sorted(sum(tours, ())) == sorted(t) and t
    assert all(cost(c, z) <= len(z)//2 for z in tours)
    odd = [z for z in tours if len(z) % 2 and len(z) > 1]
    even = [z for z in tours if not len(z) % 2]
    single = [z for z in tours if len(z) == 1]
    assert sigma >= len(single)
    assert sigma or (len(s) >= 3 and len(odd) == 1)
    # The test instances have a nonempty outside part and at most one singleton.
    assert len(single) <= 1
    while len(odd) >= 3:
        odd.append(join(c, odd.pop(), odd.pop(), odd.pop()))
    if odd:
        z = join(c, *odd)
        if single:
            z = min((u+single[0] for u in cuts(z)), key=lambda w: cost(c, w))
    else:
        z = single[0] if single else even.pop()
    r = cost(c, z) if len(z) > 1 else 1
    assert r <= (len(z)+sigma)//2

    x = min(a)
    h = {v: c[x][v]-int(v != x) for v in a}
    h = [min(h[v]+c[v][u] for v in a) for u in letters]
    d = [[h[u]+c[u][v]-h[v] for v in letters] for u in letters]
    m = [min(d[u][w] for w in s) for u in letters]
    for u, v in product(s | t, repeat=2):
        d[u][v] += m[v]-m[u]
    for u, v in product(a, s | t):
        d[u][v] = int(v not in adj[u] and any(d[v][w] == 0 for w in adj[u]))
        d[v][u] = 2-int(v in adj[u])-d[u][v]
    for u, v in product(letters, repeat=2):
        assert d[u][v] >= 0 and all(d[u][v] <= d[u][w]+d[w][v] for w in letters)

    def step(u, v):
        return d[u][v]+int(u in s and v in adj[u])

    def price(seq):
        return sum(step(u, v) for u, v in pairwise(seq))

    def insert(seq, block):
        return min((seq[:i]+b+seq[i:] for i in range(len(seq)+1)
                    for b in cuts(block)), key=price)

    seq = next(q for q in cuts(z) if len(q) == 1 or d[q[-1]][q[0]] > 0)
    w = next(v for v in sorted(s) if d[seq[-1]][v] == 0)
    seq += (w,)
    for v in sorted(s-{w}):
        seq = insert(seq, (v,))
    assert price(seq) <= len(s)+r-2
    for b in even:
        seq = insert(seq, b)
        assert price(seq) <= len(s)+(len(seq)-len(s)+sigma)//2-2
    targets, level = [], 0
    for i, u in enumerate(seq):
        if i:
            level += step(seq[i-1], u)
        targets.append(([level+x for x in d[u]], False))
        if u in s:
            targets.append(([level+2-d[v][u] for v in letters], True))
    k = level+2
    assert k <= len(c)//2
    targets.append(([k]*len(c), False))
    word = interpolate(d, [int(v in a) for v in letters], targets, a, t)
    verify(word, len(c), k, edges)


def labels(tree):
    return {q[-2] for q in tree.values() if len(q) > 1}


def grow(forest, pairs, adj, x0):
    """Only pairs eligible by the neighbor invariant are used."""
    while True:
        step = next(((tree, x, e, u, v) for tree in forest for x in tree
                     for e in pairs for u, v in (e, e[::-1]) if u in adj[x]), None)
        if step is None:
            break
        tree, x, e, u, v = step
        assert u not in x0 and v in x0
        tree[v] = tree[x]+(u, v)
        pairs.remove(e)


def success(c, tree):
    return next((p for p in paths(tree) if len(p) >= 3 and 2*cost(c, p) < len(p)), None)


def attach(c, cycle, other, tree):
    """Try the cut orders in the two-tour argument, allowing split paths."""
    for p in paths(tree):
        if z := join(c, cycle, other, p):
            return z, p
        for a, b in ((cycle, other), (other, cycle)):
            for cut in cuts(a):
                if cost(c, cut+p) <= len(cut+p)//2 and (z := join(c, cut+p, b)):
                    return z, p
    # Join two tours first and then insert a singleton.
    for a, b in product(cuts(cycle), cuts(other)):
        if 2*cost(c, a+b) < len(a+b):
            p = (min(tree),)
            if z := join(c, a+b, p):
                return z, p
    return None


def one(c, adj, cycle, q, root, pairs, x0, counts):
    counts['one root'] += 1
    tree = {root: (root,)}
    grow([tree], pairs, adj, x0)
    a = set(tree)
    outside = neighbors(adj, a)-labels(tree)
    assert outside <= set(cycle+q)
    if p := success(c, tree):
        counts['third tour'] += 1
        z = join(c, cycle, q, p)
    else:
        assert admissible(c, sorted(a))
        # Omission works whenever this attachment count permits it,
        # even if a direct join would also be possible.
        if len(outside) <= 1:
            counts['tree omission'] += 1
            return a, [tuple(v for v in t if v not in outside) for t in (cycle, q)]
        result = attach(c, cycle, q, tree)
        assert result
        counts['tree insertion'] += 1
        z, p = result
    assert z
    pairs.extend(off_path(tree, p))
    return z, []

def shifted(c, tree):
    return {x: sum(c[u][v] for u, v in pairwise(q))-len(q)//2
            for x, q in tree.items()}


def switch(c, a, b, s, z):
    """Replace one edge and recompute the two components."""
    edges = {p[-2]: (p[-3], p[-1]) for t in (a, b) for p in t.values() if len(p) > 1}
    u, v = edges.pop(s)
    h, g = shifted(c, a), shifted(c, b)
    offset = h[u]+c[u][s]+c[s][z]-1-g[z]
    assert offset == h[v]+c[v][s]+c[s][z]-1-g[z]
    x, y = next((x, y) for x, y in product(a, b) if c[x][y] != 1+offset+g[y]-h[x])

    def component(root):
        tree = {root: (root,)}
        for _ in range(len(edges)):
            for l, (i, j) in edges.items():
                if i in tree and j not in tree:
                    tree[j] = tree[i]+(l, j)
                if j in tree and i not in tree:
                    tree[i] = tree[j]+(l, i)
        return tree

    if x not in component(u):
        u, v = v, u
    edges[s] = (u, z)
    p, q = component(x), component(v)
    assert y in p and not p.keys() & q.keys() and p.keys() | q.keys() == a.keys() | b.keys()
    assert success(c, p)
    return [p, q]


def both(c, cycle, a, b, counts):
    """Insert into one odd tour. Check the estimates against actual path minima."""
    def add(p, q, z):
        assert 2*cost(c, z) < len(z)
        return z, off_path(a, p)+off_path(b, q)

    if cost(c, cycle) < len(cycle)//2:
        p, q = (min(a),), (min(b),)
        z = min((t+p for t in cuts(cycle)), key=lambda u: cost(c, u))
        return add(p, q, min((t+q for t in cuts(z)), key=lambda u: cost(c, u)))
    best = {}
    h, g = shifted(c, a), shifted(c, b)
    for tree, t, i in ((a, h, 0), (b, g, 1)):
        for z in cuts(cycle):
            u, v = z[-1], z[0]
            r = min(c[u][x]-t[x] for x in tree)
            l = min(t[x]+c[x][v] for x in tree)
            d, p = min((cost(c, z+p)-cost(c, z)-len(p)//2, p) for p in paths(tree))
            assert d == r+l-c[u][v]
            best[z, i] = (d, r, l)
            if d <= 0:
                counts['free path'] += 1
                q = (min(a if i else b),)
                w = min((t+q for t in cuts(z+p)), key=lambda u: cost(c, u))
                return add(q, p, w) if i else add(p, q, w)
    for i in (0, 1):
        assert sum(best[z, i][0] == 1 for z in cuts(cycle)) > len(cycle)//2
    z = next(z for z in cuts(cycle) if best[z, 0][0] == best[z, 1][0] == 1)
    order = []
    for i, (x, y, f, j) in enumerate(((a, b, h, g), (b, a, g, h))):
        cross = min(f[u]+c[u][v]-j[v] for u, v in product(x, y))
        d, p, q = min((cost(c, z+p+q)-cost(c, z)-len(p)//2-len(q)//2, p, q)
                      for p, q in product(paths(x), paths(y)))
        assert d == best[z, i][1]+cross+best[z, 1-i][2]-c[z[-1]][z[0]]
        order.append((d, i, p, q))
    assert sum(e[0] for e in order) <= 3
    d, i, p, q = min(order)
    assert d <= 1
    counts['common step'] += 1
    counts['order matters'] += max(e[0] for e in order) > 1
    return add(q, p, z+p+q) if i else add(p, q, z+p+q)


def restore(c, adj, cycle, forest, pairs, x0, counts):
    grow(forest, pairs, adj, x0)
    a, b = forest
    assert not admissible(c, sorted(a.keys() | b.keys()))
    assert neighbors(adj, a.keys() | b.keys()) <= labels(a) | labels(b) | set(cycle)
    if not (success(c, a) or success(c, b)):
        cross = next(((u, v, s, z) for u, v in ((a, b), (b, a))
                      for s in sorted(labels(u)) for z in v if z in adj[s]), None)
        if cross:
            a, b = switch(c, *cross)
            counts['switched'] += 1
    for x, y in ((a, b), (b, a)):
        if q := success(c, x):
            root = min(y)
            pairs.extend(off_path(x, q)+off_path(y, (root,)))
            counts['successful path'] += 1
            return one(c, adj, cycle, q, root, pairs, x0, counts)
    for x, y in ((a, b), (b, a)):
        if not neighbors(adj, x).intersection(cycle):
            root = (min(y),)
            pairs.extend(off_path(y, root))
            counts['other singleton'] += 1
            return set(x), [cycle, root]
    z, rest = both(c, cycle, a, b, counts)
    pairs.extend(rest)
    return z, []


def four(c, adj, cycle, k, pairs, x0, counts):
    a, b = k[:2]
    s = min(v for v in adj[a] if c[a][v] == c[v][b] == 0)
    if s in cycle:
        counts['four into tour'] += 1
        z = next(z for z in cuts(cycle) if z[0] == s)
        return z+k[1:]+k[:1], []
    e = next(e for e in pairs if s in e)
    pairs.remove(e)
    x, = set(e)-{s}
    assert x in x0
    counts['four into pair'] += 1
    return one(c, adj, cycle, k[:1]+(s,)+k[1:], x, pairs, x0, counts)

def ambient(n, edges, rel):
    vs = set(range(n))
    adj = [{v for v in vs if (u, v) in edges or (v, u) in edges} for u in range(n)]
    assert min(map(len, adj)) >= 2
    assert len(set(map(frozenset, adj))) == n
    seen = {0}
    for _ in vs:
        seen |= neighbors(adj, seen)
    assert seen == vs
    c = [[0 if i == j or (i, j) in rel else
          2 if (j, i) in rel and j not in adj[i] else 1 for j in range(n)]
         for i in range(n)]
    return adj, c


def check(x, s, edges, tours, counts):
    n = len(x)+len(s)+sum(map(len, tours))
    assert n % 2 and tours
    rel = reaches(n, edges)
    if not semi_transitive(edges, rel):
        return
    adj, c = ambient(n, edges, rel)
    counts['inputs'] += 1
    x0 = x.copy()
    pending = []

    def previous():
        return [z for _, partition in pending for z in partition]

    def partition(x, s, tours):
        assert neighbors(adj, x) == s
        assert sorted(list(x)+list(s)+list(sum(tours, ()))) == list(range(n))
        assert all(len(z) >= 2 and 2*cost(c, z) <= len(z) for z in tours)

    while True:
        partition(x, s, tours+previous())
        m = matching(s, x, adj)
        assert m is not None
        d = len(x)-len(s)
        if d == 0:
            tours.extend(m.items())
            break
        u = next((u for u in nonempty_subsets(s) if len(neighbors(adj, u) & x) == len(u)), None)
        if u:
            block = [(v, m[v]) for v in sorted(u)]
            drop = 0
        else:
            p = sorted((v, w) for v, w in rel if v in x and w in x)
            k = next((p+q for p, q in combinations(p, 2)
                      if all(c[a][b] == c[b][a] == 1 for a, b in product(p, q))), None)
            if k and d >= 2:
                drop, block = reduce(c, x, s, k, adj, counts)
            elif d >= 3:
                counts['group end'] += 1
                old = counts['words']
                splice(n, edges, x, consolidate(c, tours+previous()), counts)
                assert counts['words'] == old+1 and not counts['obstructions']
                return
            elif admissible(c, sorted(x)):
                counts['admissible end'] += 1
                return omit(c, adj, edges, x, tours+previous())
            else:
                forest = trees(x-set(m.values()), m, adj)
                if d == 1:
                    a, = forest
                    q = success(c, a)
                    assert q
                    tours.extend([q]+off_path(a, q))
                    break
                drop, block = 2, two(c, forest, counts)
        counts[f'drop {drop}'] += 1
        used = set().union(*block)
        y, u = used & x, used & s
        assert len(y)-len(u) == drop
        if drop in (2, 4):
            assert all(len(z) % 2 == 0 for z in block)
            if drop == 2:
                # Any saturation and spanning pair of trees on this group work.
                r = matching(u, y, adj)
                forest = trees(y-set(r.values()), r, adj)
                assert set().union(*forest) == y and not admissible(c, sorted(y))
                pending.append((forest, block))
            else:
                pending.append((k, block))
        else:
            tours.extend(block)
        x, s = x-y, s-u

    restored = 0
    odd = [q for q in tours if len(q) % 2]
    pairs = [q for q in tours if len(q) % 2 == 0]
    while len(odd) > 1:
        odd.append(join(c, odd.pop(), odd.pop(), odd.pop()))
    cycle, = odd
    while True:
        assert len(cycle) % 2 and all(len(t) == 2 and t[0] in adj[t[1]] for t in pairs)
        partition(set(), set(), [cycle]+pairs+previous())
        if not pending:
            counts['tour end'] += 1
            return finish(c, adj, edges, [cycle]+pairs)
        group, _ = pending.pop()
        restored += 1
        counts['multiple restorations'] += restored == 2
        f = four if len(group) == 4 else restore
        cycle, rest = f(c, adj, cycle, group, pairs, x0, counts)
        if rest:
            return omit(c, adj, edges, cycle, rest+pairs+previous())


def exceptions(counts):
    # Start directly at the one-root step. The tree has zero or one
    # attachment to the two triangles. Labels may have further neighbors.
    for touch in (False, True):
        m = 3 if touch else 5
        a, b = set(range(m)), list(range(m, 2*m-1))
        j = 2*m-1
        cycle, q = tuple(range(j, j+3)), tuple(range(j+3, j+6))
        edges = set(combinations(cycle, 2)) | set(combinations(q, 2))
        edges.update((z, q[0]) for z in b)
        if touch:
            edges.update([(0, b[0]), (0, b[1]), (1, b[0]), (1, j), (2, b[1]), (2, j)])
        else:
            edges.update((z, j) for z in b)
            edges.update((i, z) for i, pair in zip(sorted(a), combinations(b, 2)) for z in pair)
        n = j+6
        rel = reaches(n, edges)
        assert semi_transitive(edges, rel)
        adj, c = ambient(n, edges, rel)
        mate = matching(b, a, adj)
        root, = a-set(mate.values())
        pairs = list(mate.items())
        result, rest = one(c, adj, cycle, q, root, pairs, a, counts)
        assert result == a and len(rest) == 2
        omit(c, adj, edges, result, rest+pairs)
        counts['inputs'] += 1

    # Two surplus-one parts joined by an edge of labels. Their union
    # fails admissibility, though each part alone has constant potentials.
    low, high = set(range(5)), set(range(13, 18))
    left, right = range(5, 9), range(9, 13)
    edges = {(5, 9), (6, 18)} | set(combinations(range(18, 21), 2))
    edges.update((i, z) for i, pair in zip(sorted(low), combinations(left, 2)) for z in pair)
    edges.update((z, i) for i, pair in zip(sorted(high), combinations(right, 2)) for z in pair)
    check(low | high, set(left) | set(right), edges, [(18, 19, 20)], counts)

    # Both trees meet the low vertex of a transitive triangle. That
    # vertex also precedes one member of the second tree, which in
    # turn precedes the top. Only one insertion order fits on the
    # first step. Check every choice of the distinguished vertices.
    cycle = (9, 10, 16)
    a, b = set(range(5)), set(range(11, 16))
    left, right = range(5, 9), range(17, 21)
    core = set(combinations(cycle, 2)) | {(i, 9) for i in left}
    for tree, labs in ((a, left), (b, right)):
        core.update((i, z) for i, pair in zip(sorted(tree), combinations(labs, 2)) for z in pair)
    for i, j in product(sorted(a), sorted(b)):
        edges = core | {(i, 9), (9, j), (j, 16)}
        n = 21
        rel = reaches(n, edges)
        assert semi_transitive(edges, rel)
        adj, c = ambient(n, edges, rel)
        m = matching(set(left) | set(right), a | b, adj)
        forest = trees((a | b)-set(m.values()), m, adj)
        assert [set(t) for t in forest] == [a, b]
        old = counts['order matters']
        pairs = []
        z, rest = restore(c, adj, cycle, forest, pairs, a | b, counts)
        assert not rest and counts['order matters'] == old+1
        finish(c, adj, edges, [z]+pairs)
        counts['inputs'] += 1
        counts['tour end'] += 1


def run(rounds):
    rng = Random(145105)
    counts = Counter()
    exceptions(counts)
    for ns in range(5, 10):
        for d in range(2, 10):
            for i in range(rounds):
                t = 3 if d % 2 == 0 else 4
                n = 2*ns+d+t
                split = rng.randint(2, ns+d-2)
                perm = rng.sample(range(n-t), n-t) if i % 5 == 4 else list(range(n-t))
                s = perm[split:split+ns]
                x = perm[:split]+perm[split+ns:]
                rng.shuffle(x)
                # Start with a cycle of labels, assign distinct neighborhoods.
                choices = {frozenset((s[j-1], s[j])) for j in range(ns)}
                while len(choices) < len(x):
                    choices.add(frozenset(rng.sample(s, rng.choice((2, 2, 3)))))
                edges = {tuple(sorted((v, u))) for v, a in zip(x, sorted(map(sorted, choices)))
                         for u in a}
                if t == 3:
                    tours = [tuple(range(n-t, n))]
                    edges.update(combinations(tours[0], 2))
                    edges.add((s[0], n-t))
                else:
                    tours = [(n-4, n-3), (n-2, n-1)]
                    edges.update(tours)
                    edges.update((s[j], n-4+j) for j in range(4))
                check(set(x), set(s), edges, tours, counts)
    assert sum(counts[v] for v in ('group end', 'admissible end', 'tour end',
                                  'other singleton', 'tree omission')) == counts['inputs']
    for key in ('drop 2', 'drop 3', 'drop 4', 'multiple restorations', 'third tour',
                'tree omission', 'tree insertion', 'other singleton', 'switched',
                'four into tour', 'four into pair', 'free path', 'common step'):
        assert counts[key] > 0, (key, counts)
    print(counts)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    run(32)

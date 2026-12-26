"""Test the changes of orientation in the no-consecutive-omissions proof."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


def check(ok, *details):
    if not ok:
        raise ValueError(details)


@cache
def masks(n):
    return sorted(range(1 << n), key=int.bit_count, reverse=True)


def distances(n, arcs):
    adj = [[] for _ in range(n)]
    for x, y in arcs:
        adj[x].append(y)
    dist = []
    for x in range(n):
        row = [n]*n
        row[x] = 0
        queue = [x]
        for u in queue:
            for v in adj[u]:
                if row[v] == n:
                    row[v] = row[u]+1
                    queue.append(v)
        dist.append(row)
    return dist


def forbidden(dist):
    n = len(dist)
    return {(1 << i) | (1 << j) | (1 << k)
            for i in range(n) for k in range(n) if 2 <= dist[i][k] < n
            for j in range(n) if j != i and j != k
            and dist[i][k] == dist[i][j]+dist[j][k]}


def valid(mask, triples):
    return all(mask & t != t for t in triples)


def largest(n, triples):
    score = -1
    sets = []
    for mask in masks(n):
        if mask.bit_count() < score:
            break
        if valid(mask, triples):
            score = mask.bit_count()
            sets.append(mask)
    return score, sets


def c(vertices, edges):
    """Largest transitive induced subset, by enumerating linear extensions."""
    for size in range(len(vertices), -1, -1):
        for seq in permutations(vertices, size):
            if all((x, y) not in edges or (y, z) not in edges or (x, z) in edges
                   for x, y, z in combinations(seq, 3)):
                return size


def tails(b):
    # Local labels 0=x, 1..b in B. Include a five-cycle with three choices for x.
    if b == 5:
        cycle = [(1, 2), (2, 3), (3, 4), (4, 5), (1, 5)]
        supports = [cycle, cycle+[(0, 1)], cycle+[(0, i) for i in range(1, 6)]]
    else:
        pairs = list(combinations(range(b+1), 2))
        supports = ([e for i, e in enumerate(pairs) if m >> i & 1]
                    for m in range(1 << len(pairs)))
    for support in supports:
        edges = set(support) | {(y, x) for x, y in support}
        t = c(range(b+1), edges)
        if t != c(range(1, b+1), edges)+1:
            continue
        for flips in product((0, 1), repeat=len(support)):
            arcs = [(y, x) if flip else (x, y) for (x, y), flip in zip(support, flips)]
            if largest(b+1, forbidden(distances(b+1, arcs)))[0] == t:
                yield t, arcs


def initial(a, b):
    # A is 0,...,a-1, followed by x=a. Require the last path edge p->x.
    fixed = [(u, u+1) for u in range(a)]
    extra = [(v, u) for u, v in combinations(range(a), 2) if v > u+1]
    extra += [(u, v) for u in range(a) for v in range(a, a+b+1)
              if (u, v) not in fixed]
    for t, arcs in tails(b):
        start = fixed + [(u+a, v+a) for u, v in arcs]
        patterns = range(1 << len(extra)) if b < 5 else (0, 1, 2, (1 << len(extra))-1)
        for bits in patterns:
            yield t, start + [e for i, e in enumerate(extra) if bits >> i & 1]


def verify(a, b, t, arcs, counts):
    n, x, p = a+b+1, a, a-1
    dist = distances(n, arcs)
    g, sets = largest(n, forbidden(dist))
    check(t <= g <= t+2, a, b, arcs)
    counts["initial"] += 1
    if g <= t+1:
        return
    # Reintroducing x as a source cannot add routes between other vertices.
    source = [(v, u) if v == x else (u, v) for u, v in arcs]
    ds = distances(n, source)
    bad = forbidden(ds)
    for mask in sets:
        check(mask >> x & 1 and valid(mask ^ (1 << x), bad), a, b, arcs, mask)
        rest = [v for v in range(n) if v != x and mask >> v & 1]
        check(all(dist[i][j] == ds[i][j] for i in rest for j in rest), arcs, mask)
    g, sets = largest(n, bad)
    counts["source"] += 1
    check(g in (t+1, t+2), source)
    if g == t+1:
        return
    restored = [(p, x) if e == (x, p) else e for e in source]
    de = distances(n, restored)
    bad = forbidden(de)
    final = largest(n, bad)[0]
    check(final in (t, t+1), a, b, arcs, final)
    counts["reversal"] += 1
    for mask in sets:
        chosen = [v for v in range(a) if mask >> v & 1]
        check(len(chosen) == 2 and mask >> x & 1, a, b, source, mask)
        for v in chosen:
            keep = mask ^ (1 << x) ^ (1 << v)
            check(keep.bit_count() == t and valid(keep, bad), restored, mask, v)
            counts["retained"] += 1
    # Whenever p->x starts a shortest p,z route, its x,z tail stays shortest.
    for z in range(x+1, n):
        if de[p][z] < n and de[p][z] == 1+de[x][z]:
            check(ds[x][z] == de[x][z], source, restored, z)
            counts["suffix"] += 1


def example():
    edges = [(i, i+1) for i in range(4)] + [(1, 3)]
    values = []
    for k in range(5, 0, -1):
        fixed = [(y, x) if y < k and y > x+1 else (x, y) for x, y in edges if x < k]
        free = [(x, y) for x, y in edges if x >= k]
        scores = set()
        for flips in product((0, 1), repeat=len(free)):
            arcs = fixed + [(y, x) if flip else (x, y) for (x, y), flip in zip(free, flips)]
            scores.add(largest(5, forbidden(distances(5, arcs)))[0])
        if k == 3:
            check(scores == {3, 4}, scores)
        values.append(max(scores))
    check(values == [2, 2, 4, 4, 5], values)


if __name__ == "__main__":
    counts = Counter()
    for a in range(2, 6):
        for b in range(6-a):
            for t, arcs in initial(a, b):
                verify(a, b, t, arcs, counts)
    check(counts == Counter(initial=42754, source=7743, reversal=4547,
                            retained=29108, suffix=2447), counts)
    print("through order six", counts)
    for t, arcs in initial(2, 5):
        verify(2, 5, t, arcs, counts)
    check(counts == Counter(initial=43002, source=7843, reversal=4621,
                            retained=29548, suffix=2553), counts)
    print("including five-cycle cases", counts)
    example()

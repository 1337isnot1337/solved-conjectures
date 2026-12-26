"""Finite graph-level check of the upper interval for joins of X with H."""
from functools import cache
from itertools import combinations, permutations


def check(test, *why):
    if not test:
        raise ValueError(why)


def largest_transitive(y, edges):
    """Find a largest induced comparability subgraph, in topological order."""
    both = edges | {(b, a) for a, b in edges}
    for size in range(len(y), -1, -1):
        for order in permutations(y, size):
            if not any((a, b) in both and (b, c) in both and (a, c) not in both
                       for a, b, c in combinations(order, 3)):
                return order


@cache
def masks(n):
    return sorted(range(1 << n), key=int.bit_count, reverse=True)


def gp(n, arcs):
    """Exact directed distances by BFS and general position by subsets."""
    adj = [[] for _ in range(n)]
    for a, b in arcs:
        adj[a].append(b)
    d = []
    for a in range(n):
        row = [n] * n
        row[a] = 0
        queue = [a]
        for b in queue:
            for c in adj[b]:
                if row[c] == n:
                    row[c] = row[b] + 1
                    queue.append(c)
        d.append(row)
    bad = set()
    for a in range(n):
        for c, dist in enumerate(d[a]):
            if 2 <= dist < n:
                for b in range(n):
                    if b != a and b != c and d[a][b] + d[b][c] == dist:
                        bad.add((1 << a) | (1 << b) | (1 << c))
    return next(mask.bit_count() for mask in masks(n)
                if all(mask & t != t for t in bad))


def seed(x, y, edges):
    """Search for a spanning path, truncating X only for r > s+1."""
    x = x[:len(y)+1]

    def extend(path, rest):
        if not rest:
            return path
        for v in rest:
            if path and tuple(sorted((path[-1], v))) not in edges:
                continue
            result = extend(path+(v,), tuple(w for w in rest if w != v))
            if result:
                return result

    return extend((), x+y)


def trim(path, x):
    if path[0] not in x or sum(v in x for v in path) > 2:
        return path[1:]
    if path[-1] not in x:
        return path[:-1]
    return path[:1]+path[2:]


def test(r, s, h):
    n = r+s
    x, y = tuple(range(r)), tuple(range(r, n))
    edges = h | {(a, b) for a in x for b in y}
    path = seed(x, y, edges)
    if not path:
        check(r < s-1, r, h)
        return 0, 0
    maximum = r+len(largest_transitive(y, h))
    scores = set()
    steps = clones = 0
    while True:
        # The empty path records the maximum construction on the full graph.
        check(not path or (sum(v in x for v in path) >= 2 and
              all(tuple(sorted(e)) in edges for e in zip(path, path[1:]))), path)
        pos = {v: i for i, v in enumerate(path)}
        top = largest_transitive(tuple(v for v in y if v not in pos), h)

        def forward(a, b):
            if a in pos and b in pos:
                return pos[b] == pos[a]+1 or pos[a] > pos[b]+1
            if a in pos or b in pos:
                return a in pos
            if a in x or b not in top:
                return True
            return a in top and top.index(a) < top.index(b)

        arcs = [(a, b) if forward(a, b) else (b, a) for a, b in edges]
        val = gp(n, arcs)
        goal = (2 if path else 0)+sum(v not in pos for v in x)+len(top)
        check(val == goal, r, h, path, val, goal)
        scores.add(val)
        steps += 1
        if not path:
            break
        path = trim(path, x) if len(path) > 3 else ()
    check(scores == set(range(max(2, r-s+1), maximum+1)), r, h, scores)
    if r > s+1:
        # Consecutive original positions have distinct indices. Clone only X.
        pos = [2*(i % (s+1)) for i in x] + list(range(1, 2*s, 2))
        k = (r+s)//(s+1)
        prev = None
        for i in [None] + list(range(s+1, r)):
            if i is not None:
                pos[i] = 0
            arcs = [(a, b) if pos[b] == pos[a]+1 or pos[a] > pos[b]+1 else (b, a)
                    for a, b in edges]
            val = gp(n, arcs)
            check(val <= 2*k if prev is None else abs(val-prev) <= 1, r, h, i, val)
            scores.add(val)
            prev = val
            clones += 1
        check(prev >= r-s and set(range(2*k, maximum+1)) <= scores, r, h, scores)
    return steps, clones


if __name__ == "__main__":
    graphs = included = cores = transfers = 0
    for s in range(1, 6):
        for r in range(2, 8):
            pairs = list(combinations(range(r, r+s), 2))
            for bits in range(1 << len(pairs)):
                h = {e for i, e in enumerate(pairs) if bits >> i & 1}
                steps, clones = test(r, s, h)
                graphs += 1
                included += steps > 0
                cores += steps
                transfers += clones
    counts = graphs, included, cores, transfers
    check(counts == (6594, 6581, 54132, 2488), counts)
    print("Joins, eligible, core constructions, clone constructions",
          graphs, included, cores, transfers)

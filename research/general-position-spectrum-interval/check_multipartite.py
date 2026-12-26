"""Finite regression of MULTIPARTITE.md by directed distances and vertex subsets."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product


def check(test, *why):
    if not test:
        raise ValueError(why)


def shapes(n, top):
    """Integer partitions in nonincreasing order."""
    if not n:
        yield ()
    for r in range(1, min(n, top) + 1):
        for tail in shapes(n-r, r):
            yield (r,) + tail


def labels(parts):
    return [i for i, size in enumerate(parts) for _ in range(size)]


def edges(parts):
    side = labels(parts)
    return [(a, b) for a, b in combinations(range(len(side)), 2) if side[a] != side[b]]


@cache
def subsets(n):
    return sorted(range(1 << n), key=int.bit_count, reverse=True)


def gp(n, arcs, chosen=0, two_only=False):
    """BFS and directed distance equalities, as in check_unicyclic.py."""
    adj = [[] for _ in range(n)]
    for a, b in arcs:
        adj[a].append(b)
    dist = []
    for x in range(n):
        row = [n] * n
        row[x] = 0
        queue = [x]
        for y in queue:
            for z in adj[y]:
                if row[z] == n:
                    row[z] = row[y] + 1
                    queue.append(z)
        dist.append(row)
    bad = set()
    for x in range(n):
        for z in range(n):
            if 2 <= dist[x][z] < n:
                for y in range(n):
                    if y != x and y != z and dist[x][y] + dist[y][z] == dist[x][z]:
                        bad.add((1 << x) | (1 << y) | (1 << z))
    if two_only:
        return len(bad) == n*(n-1)*(n-2)//6
    check(all(chosen & t != t for t in bad), arcs, chosen)
    for mask in subsets(n):
        if all(mask & t != t for t in bad):
            return mask.bit_count()


def constructions(parts):
    n, r = sum(parts), parts[0]
    s = n-r
    m = min(n, 2*s+1)
    graph = edges(parts)
    check(gp(n, graph) == n, parts)
    path = [None] * m
    order = list(range(min(r, s+1))) + list(range(r, n))
    for pos, v in zip(list(range(0, m, 2))+list(range(1, m, 2)), order, strict=True):
        path[pos] = v
    check(all(tuple(sorted(e)) in graph for e in zip(path, path[1:])), path)
    for a in range(3, m+1):
        index = {v: i for i, v in enumerate(path[:a])}

        def forward(x, y):
            if x not in index or y not in index:
                return y not in index
            return index[y] == index[x]+1 or index[x] > index[y]+1

        arcs = [(x, y) if forward(x, y) else (y, x) for x, y in graph]
        chosen = sum(1 << v for v in range(n) if v not in index or index[v] in (0, 2))
        check(gp(n, arcs, chosen) == n-a+2, parts, a)
    count = m-1
    if r > s+1:
        # Positions 0,2,...,2s belong to X, positions 1,3,...,2s-1 to Y.
        pos = [2*(i % (s+1)) for i in range(r)] + list(range(1, 2*s, 2))
        prev = None
        for i in [None] + list(range(s+1, r)):
            if i is not None:
                pos[i] = 0
            arcs = [(x, y) if pos[y] == pos[x]+1 or pos[x] > pos[y]+1 else (y, x)
                    for x, y in graph]
            val = gp(n, arcs)
            if prev is None:
                q, t = divmod(r, s+1)
                check(val <= 2*q+(t > 0)+(t > 2), parts, val)
            else:
                check(abs(val-prev) <= 1, parts, i)
            prev = val
            count += 1
        check(prev >= r-s, parts)
    return count


def exhaustive(parts):
    graph = edges(parts)
    n, r = sum(parts), parts[0]
    values = set()
    for flips in product((False, True), repeat=len(graph)):
        arcs = [(y, x) if swap else (x, y) for (x, y), swap in zip(graph, flips)]
        values.add(gp(n, arcs))
    check(values == set(range(min(values), n+1)), parts, values)
    check((2 in values) == (r <= n-r+1 or parts == (4, 2)), parts)
    return 1 << len(graph)


def arbitrary_small_side(r, s):
    """Test the obstruction on X joined to an arbitrary graph on Y."""
    n = r+s
    pairs = list(combinations(range(r, n), 2))
    count = 0
    found = False
    for side in product((0, 1, -1), repeat=len(pairs)):
        yy = [(a, b) if sign == 1 else (b, a)
              for (a, b), sign in zip(pairs, side) if sign]
        # Permuting the independent X vertices sorts their out-neighbourhoods.
        for profiles in combinations_with_replacement(range(1 << s), r):
            xy = [(x, r+j) if p >> j & 1 else (r+j, x)
                  for x, p in enumerate(profiles) for j in range(s)]
            if gp(n, yy+xy, two_only=True):
                check((r, s) == (4, 2) and not yy, yy, profiles)
                found = True
            count += 1
    check(found == ((r, s) == (4, 2)), r, s)
    return count


if __name__ == "__main__":
    graphs = oriented = constructed = 0
    for n in range(2, 13):
        for parts in shapes(n, n-1):
            graphs += 1
            constructed += constructions(parts)
            if n <= 6:
                oriented += exhaustive(parts)
    check((graphs, constructed, oriented) == (259, 2369, 71030), graphs, constructed, oriented)
    print("multipartite graphs", graphs, "construction checks", constructed,
          "exhaustive orientations through order six", oriented)
    joined = sum(arbitrary_small_side(r, s) for s in range(1, 4)
                 for r in range(s+2, 10-s))
    check(joined == 68640, joined)
    print("independent side with arbitrary opposite graph", joined)

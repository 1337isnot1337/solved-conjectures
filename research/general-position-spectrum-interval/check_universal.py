"""Check the universal vertex transfer and component constructions in UNIVERSAL.md."""
from functools import cache
from itertools import combinations, permutations, product


def check(ok, *detail):
    if not ok:
        raise ValueError(detail)


@cache
def by_size(n):
    return sorted(range(1 << n), key=int.bit_count, reverse=True)


def gp(n, arcs):
    """Directed distances and all forbidden triples, as in check_unicyclic.py."""
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
    distance = []
    for x in range(n):
        row = [n] * n
        row[x] = 0
        queue = [x]
        for u in queue:
            for v in adj[u]:
                if row[v] == n:
                    row[v] = row[u]+1
                    queue.append(v)
        distance.append(row)
    bad = set()
    for x in range(n):
        for z in range(n):
            if 2 <= distance[x][z] < n:
                for y in range(n):
                    if y not in (x, z) and distance[x][y]+distance[y][z] == distance[x][z]:
                        bad.add((1 << x) | (1 << y) | (1 << z))
    for mask in by_size(n):
        if all(mask & t != t for t in bad):
            return mask.bit_count()


def component_paths(adj):
    remaining = set(range(len(adj)))
    paths = []
    while remaining:
        part = [min(remaining)]
        remaining.remove(part[0])
        for u in part:
            for v in sorted(adj[u] & remaining):
                part.append(v)
                remaining.remove(v)
        for path in permutations(part):
            if all(v in adj[u] for u, v in zip(path, path[1:])):
                paths.append(path)
                break
        else:
            return None
    return sorted(paths, key=len, reverse=True)


def comparability_number(adj):
    """Enumerate linear extensions of possible transitive induced orientations."""
    n = len(adj)
    for size in range(n, -1, -1):
        for order in permutations(range(n), size):
            if all(y not in adj[x] or z not in adj[y] or z in adj[x]
                   for x, y, z in combinations(order, 3)):
                return size


def verify(adj, paths, edges):
    z = len(adj)
    d = len(paths)
    nontrivial = sum(len(path) >= 2 for path in paths)
    low, middle, high = max(2, d), d+nontrivial, 1+comparability_number(adj)
    sequence = [x for path in paths for x in path]
    forward = {(a, b) for path in paths for a, b in zip(path, path[1:])}
    index = {v: i for i, v in enumerate(sequence)}
    oriented = [(u, v) if (u, v) in forward or
                ((v, u) not in forward and index[u] > index[v]) else (v, u)
                for u, v in edges]
    seen = set()
    constructions = 0
    for j in range(nontrivial+1):
        goal = middle-j
        if goal < low:
            continue
        # For one nontrivial component, prepend z to its sole spanning path.
        if d == 1:
            out = {paths[0][0]}
        elif j:
            out = {path[0] for path in paths[:j]}
        else:
            out = set(paths[0])
        arcs = oriented + [(z, v) if v in out else (v, z) for v in sequence]
        check(gp(z+1, arcs) == goal, edges, paths, j)
        constructions += 1
        seen.add(goal)

    # At each deletion, range over every orientation of the free part B.
    previous = None
    trials = 0
    for cut in range(z+1):
        b = set(sequence[:cut])
        fixed = [(z, v) if v in b else (v, z) for v in sequence]
        free = []
        for u, v in oriented:
            if u in b and v in b:
                free.append((u, v))
            else:
                fixed.append((v, u) if u in b else (u, v))
        best = 0
        for flips in product((0, 1), repeat=len(free)):
            arcs = fixed + [(v, u) if t else (u, v) for (u, v), t in zip(free, flips)]
            best = max(best, gp(z+1, arcs))
            trials += 1
        if previous is None:
            check(best == middle+1, paths, best)
        else:
            check(abs(best-previous) <= 1, edges, paths, cut, best, previous)
        previous = best
        seen.add(best)
    check(previous == high and seen == set(range(low, high+1)), edges, paths, seen)
    return constructions, trials


if __name__ == "__main__":
    check(gp(1, []) == 1)
    total = eligible = lower = transfer = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            total += 1
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            adj = [set() for _ in range(n)]
            for u, v in edges:
                adj[u].add(v)
                adj[v].add(u)
            paths = component_paths(adj)
            if paths is not None:
                eligible += 1
                count, trials = verify(adj, paths, edges)
                lower += count
                transfer += trials
    check((total, eligible, lower, transfer) == (1099, 980, 1340, 84818),
          total, eligible, lower, transfer)
    print("labelled graphs, eligible, low constructions, transfer trials",
          total, eligible, lower, transfer)

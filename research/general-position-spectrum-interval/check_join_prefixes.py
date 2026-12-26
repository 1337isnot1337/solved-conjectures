"""Check the traceable join prefix optimization by exhaustive orientations."""
from functools import cache
from itertools import combinations, permutations, product


def check(ok, *details):
    if not ok:
        raise ValueError(details)


@cache
def subsets(n):
    return sorted(range(1 << n), key=int.bit_count, reverse=True)


def scores(n, arcs, core):
    """Compute gp and the core cap plus induced transitivity by vertex subsets."""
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
    bad, two = set(), set()
    for x in range(n):
        for z in range(n):
            if 2 <= dist[x][z] < n:
                for y in range(n):
                    if y not in (x, z) and dist[x][y]+dist[y][z] == dist[x][z]:
                        triple = (1 << x) | (1 << y) | (1 << z)
                        bad.add(triple)
                        if dist[x][z] == 2:
                            two.add(triple)
    # A directed two-edge path without a forward shortcut is a geodesic.
    gp = next(m.bit_count() for m in subsets(n) if all(m & t != t for t in bad))
    cap = next(m.bit_count() for m in subsets(n)
               if (m & core).bit_count() <= 2 and all(m & t != t for t in two))
    return gp, cap


def comparability(vertices, edges):
    """Check induced transitive orientations by trying their linear extensions."""
    for size in range(len(vertices), -1, -1):
        for order in permutations(vertices, size):
            if all((x, y) not in edges or (y, z) not in edges or (x, z) in edges
                   for x, y, z in combinations(order, 3)):
                return size


def cases():
    # In encounter order the two factors have labels 0..j-1 and j..j+k-1.
    # A break in J calls for a K separator. The first two K vertices are adjacent.
    for j in (2, 3):
        for k in range(j, 5):
            # Omit the all-breaks mask to leave at least one edge on a J path.
            for mask in range((1 << (j-1))-1):
                path = [j, j+1]
                sep = j+2
                for i in range(j):
                    if i and mask >> (i-1) & 1:
                        path.append(sep)
                        sep += 1
                    path.append(i)
                required = set(zip(path, path[1:]))
                pairs = list(combinations(range(j), 2)) + list(combinations(range(j, j+k), 2))
                extra = [e for e in pairs if e not in required]
                for bits in range(1 << len(extra)):
                    yield j, k, path, [e for e in pairs if e in required] + [
                        e for t, e in enumerate(extra) if bits >> t & 1]
    # Three J paths, then a five-cycle left over in K.
    yield 4, 4, [4, 5, 0, 6, 1, 7, 2, 3], [(2, 3), (4, 5)]
    yield 2, 7, [2, 3, 0, 1], [(0, 1), (2, 3), (4, 5), (5, 6), (6, 7), (7, 8), (4, 8)]


def verify(j, k, path, internal):
    n = j+k
    pairs = internal + list(product(range(j), range(j, n)))
    edges = set(pairs) | {(y, x) for x, y in pairs}
    check(all(e in edges for e in zip(path, path[1:])), path)
    previous = None
    trials = 0
    for size in range(len(path)+1):
        pos = {v: i for i, v in enumerate(path[:size])}
        core = sum(1 << v for v in pos)
        fixed, free = [], []
        for x, y in pairs:
            if x in pos and y in pos:
                forward = pos[y] == pos[x]+1 or pos[x] > pos[y]+1
            elif x in pos or y in pos:
                forward = x in pos
            elif x < j <= y:
                forward = True
            else:
                free.append((x, y))
                continue
            fixed.append((x, y) if forward else (y, x))
        best = bound = 0
        for bits in product((0, 1), repeat=len(free)):
            arcs = fixed + [(y, x) if flip else (x, y)
                            for (x, y), flip in zip(free, bits)]
            gp, cap = scores(n, arcs, core)
            best = max(best, gp)
            bound = max(bound, cap)
            trials += 1
        check(best == bound, path, internal, size, best, bound)
        if previous is None:
            check(best == comparability(range(j), edges)+comparability(range(j, n), edges),
                  path, internal, best)
        else:
            check(abs(best-previous) <= 1, path, internal, size, previous, best)
        previous = best
    check(previous == 2+comparability(set(range(j, n))-set(path), edges), path, internal)
    return len(path)+1, trials


if __name__ == "__main__":
    count = steps = trials = 0
    for args in cases():
        prefixes, choices = verify(*args)
        count += 1
        steps += prefixes
        trials += choices
    check((count, steps, trials) == (399, 2647, 36168), count, steps, trials)
    print("path and graph cases", count, "prefixes", steps, "orientations", trials)

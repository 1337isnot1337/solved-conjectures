"""Check the long-edge parity criterion on small cores. Python 3.10+."""
from itertools import combinations

def cubic_graphs(n):
    # Choose missing neighbours of the least unfinished vertex, without repetition.
    def grow(v, deg, chosen):
        if v == n:
            yield chosen
            return
        available = [i for i in range(v+1, n) if deg[i] < 3]
        for others in combinations(available, 3-deg[v]):
            new = deg.copy()
            new[v] = 3
            for w in others:
                new[w] += 1
            yield from grow(v+1, new, chosen+[(v, w) for w in others])
    yield from grow(0, [0]*n, [])


def forest(n, edges, long):
    """Return the omitted edge indices and component count, or None."""
    adj = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        if i in long:
            adj[a].append((b, i))
            adj[b].append((a, i))

    parent = {}
    omitted = set()
    odd = [1] * n
    components = 0
    for root in range(n):
        if root in parent:
            continue
        components += 1
        parent[root] = None
        order = [root]
        for a in order:
            for b, i in adj[a]:
                if b not in parent:
                    parent[b] = (a, i)
                    order.append(b)
        for b in reversed(order[1:]):
            if odd[b]:
                a, i = parent[b]
                omitted.add(i)
                odd[a] ^= 1
        if odd[root]:
            return None
    return omitted, components


def expand(n, edges, long):
    """Lift to a simple graph. Give long loops two internal vertices."""
    rows = [0] * n
    paths = []
    required = 0
    for i, (a, b) in enumerate(edges):
        path = [a]
        if i in long:
            for _ in range(2 if a == b else 1):
                path.append(len(rows))
                rows.append(0)
        else:
            required |= (1 << a) | (1 << b)
        path.append(b)
        for x, y in zip(path, path[1:]):
            assert x != y and not (rows[x] >> y & 1)
            rows[x] |= 1 << y
            rows[y] |= 1 << x
        paths.append(sum(1 << x for x in set(path)))
    return rows, paths, required


def induced(rows, selected):
    bits = selected
    while bits:
        bit = bits & -bits
        if (rows[bit.bit_length()-1] & selected).bit_count() != 2:
            return False
        bits ^= bit
    return True


def optimum(n, rows, required):
    # Enumerate vertex sets in the expanded graph independently of the forest.
    free = ((1 << len(rows)) - 1) ^ required
    subset = free
    best = None
    while True:
        selected = required | subset
        if induced(rows, selected):
            covered = (selected & ((1 << n)-1)).bit_count()
            best = max(best or 0, covered)
        if not subset:
            return best
        subset = (subset-1) & free


def minimum_odd_size(n, edges, long):
    # Minimum number of edges for each possible set of odd-degree vertices.
    costs = {0: 0}
    for i in long:
        a, b = edges[i]
        change = (1 << a) ^ (1 << b)
        for state, cost in list(costs.items()):
            target = state ^ change
            costs[target] = min(costs.get(target, len(edges)+1), cost+1)
    return costs.get((1 << n)-1)


def check(n, edges, long):
    rows, paths, required = expand(n, edges, long)
    best = optimum(n, rows, required)
    result = forest(n, edges, long)
    minimum = minimum_odd_size(n, edges, long)
    assert (best is None) == (result is None) == (minimum is None)
    if result is None:
        return None
    omitted, components = result
    assert best == 3*n//2 - minimum
    selected = 0
    for i, path in enumerate(paths):
        if i not in omitted:
            selected |= path
    assert required & selected == required and induced(rows, selected)
    covered = (selected & ((1 << n)-1)).bit_count()
    assert covered == 3*n//2 - len(omitted)
    bound = n//2 + components
    assert bound <= covered <= best
    return best, bound


def main():
    total = eligible = sharp = 0
    for n in (4, 6):
        for edges in cubic_graphs(n):
            for mask in range(1 << len(edges)):
                total += 1
                long = {i for i in range(len(edges)) if mask >> i & 1}
                result = check(n, edges, long)
                if result is not None:
                    eligible += 1
                    best, bound = result
                    sharp += best == bound
    assert (total, eligible) == (35904, 17061)
    print(total, "cases,", eligible, "eligible,", sharp, "sharp under the edge constraint")

    # Additional checks where suppression gives a multigraph.
    loops = [(0, 0), (1, 1), (0, 1)]
    assert check(2, loops, {0, 1}) is None
    assert check(2, loops, {0, 1, 2}) == (2, 2)
    assert check(2, [(0, 1)] * 3, {1, 2}) == (2, 2)
    star = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    assert check(4, star, {0, 1, 2}) == (3, 3)
    rows, _, _ = expand(4, star, {0, 1, 2})
    assert optimum(4, rows, 0) == 3
    print("Loop, parallel-edge and sharp star examples passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    main()

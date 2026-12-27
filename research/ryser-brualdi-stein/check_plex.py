"""Finite controls for PLEX-PARTITIONS.md. Run alongside check_mates.py."""

from collections import Counter
from random import Random

from check_mates import matching, square


def verify(cells, n, arrays, g, k):
    assert len(arrays)*g == n
    for data in arrays:
        assert set(data) == set(cells)
        assert min(data.values()) >= 0
        for a in range(3):
            count = Counter()
            for v in cells:
                count[v[a]] += data[v]
            assert count == {i: g*k for i in range(n)}
    assert all(sum(data[v] for data in arrays) == k for v in cells)


def pairs(n, k):
    cells = square(n)
    half = n//2
    t = half+(-k) % half
    b = (k+t)//half
    rows, extra = (t+1)//2, t % 2
    slots = [[j for j in range(half) for _ in range(2)] for _ in range(rows)]
    if extra:
        for j in range(half-1):
            slots[j % rows].remove(j)
            slots[j % rows].append(half-1)
    groups = [set() for _ in range(half)]
    counts = [Counter() for _ in groups]
    for i, row in enumerate(slots):
        assert len(row) == n and max(Counter(row).values()) <= 4
        edges = {v: [x for x, j in enumerate(row)
                     if all(counts[j][a, v[a]] < 6 for a in (1, 2))]
                 for v in cells if v[0] == i}
        assert all(len(xs) >= n//2 for xs in edges.values())
        assert min(Counter(x for xs in edges.values() for x in xs).values()) >= n//2
        for x, v in matching(edges).items():
            j = row[x]
            counts[j].update(enumerate(v))
            groups[j].add(v)
    arrays = []
    for j, (group, count) in enumerate(zip(groups, counts)):
        bonus = extra if j == half-1 else 0
        assert len(group) == t+bonus*half
        assert max(count.values()) <= 6
        arrays.append({v: b+bonus+n*(v in group)-sum(count[x] for x in enumerate(v))
                       for v in cells})
    verify(cells, n, arrays, 2, k)


def round_zero(num, denominator):
    # Keep the numerators integral and use alternating changes around a cycle.
    data = num.copy()
    while True:
        graph = {}
        for (j, v), x in data.items():
            if x % denominator:
                graph.setdefault(j, []).append(v)
                graph.setdefault(v, []).append(j)
        if not graph:
            break
        assert all(len(adjacency) > 1 for adjacency in graph.values())
        path = [next(iter(graph))]
        while True:
            v = next(w for w in graph[path[-1]] if len(path) == 1 or w != path[-2])
            if v in path:
                path = path[path.index(v):]
                break
            path.append(v)
        cycle = [(x, y) if isinstance(x, int) else (y, x)
                 for x, y in zip(path, path[1:]+path[:1])]
        assert len(cycle) % 2 == 0
        step = min((data[e] if i % 2 else -data[e]) % denominator
                   for i, e in enumerate(cycle))
        assert step
        for i, e in enumerate(cycle):
            data[e] += -step if i % 2 else step
    assert all(abs(x-num[e]) < denominator for e, x in data.items())
    return {e: x//denominator for e, x in data.items()}


def signed(n, k, rng):
    # A cyclic square of odd order, or the elementary abelian group of order 4 or 8.
    cells = square(n) if n % 2 else [(i, j, i ^ j) for i in range(n) for j in range(n)]
    mult = {4: [0, 2, 3, 1], 8: [0, 2, 4, 6, 3, 1, 7, 5]}.get(n, list(range(n)))
    U = {v: int(v[1] == mult[v[0]]) for v in cells}
    assert len({v[2] for v in cells if U[v]}) == n
    # Add differences of signed 2-weights to make large signed entries.
    for _ in range(5):
        x, y = rng.sample(cells, 2)
        for v in cells:
            U[v] += sum(int(v[a] == x[a])-int(v[a] == y[a]) for a in range(3))
            U[v] += n*(int(v == y)-int(v == x))
    B = [{v: k*U[v] for v in cells} for _ in range(n-1)]
    B.append({v: k-(n-1)*k*U[v] for v in cells})
    z = round_zero({(j, v): n*B[j][v]-k for j in range(n) for v in cells}, n*n)
    assert all(sum(z[j, v] for j in range(n)) == 0 for v in cells)
    arrays = []
    for j in range(n):
        assert sum(z[j, v] for v in cells) == 0
        sums = Counter()
        for v in cells:
            for x in enumerate(v):
                sums[x] += z[j, v]
        arrays.append({v: B[j][v]-n*z[j, v]+sum(sums[x] for x in enumerate(v))
                       for v in cells})
    verify(cells, n, arrays, 1, k)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for these checks.")
    for n in range(2, 31, 2):
        for k in range(8*n, 8*n+n//2):
            pairs(n, k)
    print("All residues of the two-plex construction through order 30 passed")
    rng = Random(2443)
    for n in (3, 4, 5, 7, 8, 9):
        for k in (4*n*n, 4*n*n+1, 4*n*n+n+2):
            signed(n, k, rng)
    print("All 18 signed weight rounding cases passed")

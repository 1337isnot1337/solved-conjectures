"""Finite checks supporting the written proof. Run with python3 -I -B."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def order(adj, pool):
    """Return a degeneracy order and its width."""
    remaining = set(pool)
    out = []
    d = 0
    while remaining:
        k, v = min((len(adj[v] & remaining), v) for v in remaining)
        d = max(d, k)
        remaining.remove(v)
        out.append(v)
    return out[::-1], d


def close(adj, pool, seed, d):
    closed = set(seed)
    assert closed <= pool
    while True:
        extra = {v for v in pool - closed if len(adj[v] & closed) >= 4 * d}
        if not extra:
            assert 4 * (len(closed) - len(seed)) <= len(closed)
            return closed
        closed.update(extra)


def prefixes(adj, pool, weights, d):
    """Test the reserve order even if the heaviest prefix takes extra vertices."""
    exceptional = {v for v in pool if weights[v] > 1}
    total = sum(weights[v] for v in exceptional)
    seeds = set()
    used = set()
    grown = 0
    for v in sorted(exceptional, key=lambda x: (-weights[x], x)):
        seeds.add(v)
        closed = close(adj, pool, seeds, d)
        assert used <= closed
        block, width = order(adj, closed - used)
        grown += int(len(block) > 1)
        assert width <= d
        for u in block:
            assert len(adj[u] & used) < 5 * d
            assert (len(used) + 1) * weights[u] <= 2 * total
            used.add(u)
        assert used == closed
    assert exceptional <= used
    assert all(len(adj[v] & used) < 4 * d for v in pool - used)
    return used, grown


def propagate(adj, pool, sources, d):
    """Compute exact integer weights using distance in the induced subgraph."""
    M = max(1, max(map(len, adj), default=0))
    base = 2 * M
    z = {v: base ** (2 + v % 4) if v in sources else 0 for v in pool}
    weights = {v: 1 for v in pool}
    for source in sources:
        wave = {source}
        seen = set()
        power = z[source]
        while wave and power > 1:
            seen.update(wave)
            for v in wave:
                weights[v] = max(weights[v], power)
            wave = set().union(*(adj[v] for v in wave)) & (pool - seen)
            power //= base
    assert sum(w for w in weights.values() if w > 1) <= 2 * sum(z.values())
    for v in pool:
        assert weights[v] >= z[v]
        assert all(weights[u] <= base * weights[v] for u in adj[v] & pool)
    return prefixes(adj, pool, weights, d)


def peel(adj, cutoff, global_cutoff, steps):
    """Use smaller degree thresholds to exercise every type of placement."""
    universe = set(range(len(adj)))
    d = max(1, order(adj, universe)[1])
    remaining = universe.copy()
    layers = []
    for _ in range(steps):
        seed = {v for v in remaining if len(adj[v] & remaining) > cutoff}
        deep = close(adj, remaining, seed, d)
        layer = remaining - deep
        assert len(deep) * cutoff <= 4 * d * len(remaining)
        assert all(len(adj[v] & layer) <= cutoff for v in layer)
        assert all(len(adj[v] & deep) < 4 * d for v in layer)
        layers.append(layer)
        remaining = deep
    core = close(adj, universe, remaining | {
        v for v in universe if len(adj[v]) > global_cutoff
    }, d)
    outside = universe - core
    assert all(len(adj[v]) <= global_cutoff for v in outside)
    assert all(len(adj[v] & core) < 4 * d for v in outside)
    reserve, _ = propagate(adj, outside, {v for v in outside if v % 11 == 0}, d)
    used = core | reserve
    for layer in layers[::-1]:
        for v in layer - used:
            assert len(adj[v] & used) < 12 * d
        used |= layer
    assert used == universe
    return bool(core), bool(reserve), bool(universe - core - reserve)


def check_graphs():
    count = trials = grown = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        pool = set(range(n))
        for mask in range(1 << len(pairs)):
            adj = graph(n, [e for i, e in enumerate(pairs) if mask >> i & 1])
            d = max(1, order(adj, pool)[1])
            for bits in range(1 << n):
                seed = {i for i in pool if bits >> i & 1}
                val = {i: (2 + i) if i in seed else 1 for i in pool}
                closed, more = prefixes(adj, pool, val, d)
                assert closed == close(adj, pool, seed, d)
                grown += more
                trials += 1
            propagate(adj, pool, {0}, d)
            peel(adj, 1, 2, 2)
            count += 1
    assert grown > 0
    # Adjacent stars joined through a centre. For d=2 also add a bipartite graph.
    for d in (1, 2):
        spokes = 5 * d
        edges = [(0, i) for i in range(1, spokes + 1)]
        n = 1 + spokes
        for i in range(1, spokes + 1):
            leaves = 10 * d + i
            edges.extend((i, x) for x in range(n, n + leaves))
            n += leaves
        if d == 2:
            edges.extend(product(range(n, n + 2), range(n + 2, n + 42)))
            n += 42
        # Add a long path to test decay and leave ordinary vertices.
        edges.extend((i, i + 1) for i in range(n, n + 50))
        adj = graph(n + 51, edges)
        assert order(adj, range(len(adj)))[1] == d
        pool = set(range(len(adj)))
        _, more = prefixes(adj, pool, {i: 2 if 1 <= i <= spokes else 1
                                       for i in pool}, d)
        assert more > 0
        assert all(peel(adj, 8 * d, 12 * d, 3))
    print(f"{count} labelled graphs, {trials} seed sets, {grown} enlarged blocks")


def check_neutralization():
    """Enumerate a six-vertex example, including the collision fallback."""
    sizes = (2, 2, 3, 3, 3, 3)
    masks = range(1 << len(sizes))
    all_choices = tuple(product(*(range(k) for k in sizes)))
    laws = []
    fallback = different_order = comparisons = 0

    # Each law maps a complete tuple to the reciprocal of its probability.
    for mask in masks:
        law = {}
        for x in all_choices:
            pools = (
                (0, 1), (0, 1),
                (0,) if x[0] else (0, 1, 2),
                (0,) if x[1] else (0, 1, 2),
                (0,) if x[0] or x[1] else (0, 1, 2),
                (0,) if x[2] == 2 or x[4] == 2 else (0, 1, 2),
            )
            # Threshold two in each part.
            key = lambda v: (len(pools[v]) >= 2, v)
            blocks = ((0, 1), sorted((2, 3, 4), key=key), (5,))
            counts = []
            for block in blocks:
                used = set()
                for v in block:
                    available = set(pools[v]) - used
                    if mask >> v & 1:
                        allowed = range(sizes[v])
                    elif 2 * len(available) < len(pools[v]):
                        allowed = pools[v]
                        fallback += 1
                    else:
                        allowed = available
                    counts.append(len(allowed) if x[v] in allowed else 0)
                    used.add(x[v])
            if prod(counts):
                law[x] = prod(counts)
                different_order += int(blocks[1][0] != 2)
        assert sum(Fraction(1, v) for v in law.values()) == 1
        laws.append(law)

    for mask in masks:
        for r in (1, 2):
            for chosen in combinations(range(6), r):
                j = sum(1 << i for i in chosen)
                if mask & j:
                    continue
                neutral = laws[mask | j]
                marginal = {}
                for x, den in neutral.items():
                    y = tuple(x[v] for v in chosen)
                    marginal[y] = marginal.get(y, 0) + Fraction(1, den)
                k = prod(sizes[i] for i in chosen)
                assert len(marginal) == k and set(marginal.values()) == {Fraction(1, k)}
                for x, den in laws[mask].items():
                    defect = (1, 1, 2 if x[0] else 1, 2 if x[1] else 1,
                              2 if x[0] or x[1] else 1,
                              2 if x[2] == 2 or x[4] == 2 else 1)
                    # Twice gamma is three.
                    assert neutral[x] <= den * prod(3 * defect[i] for i in chosen)
                    comparisons += 1
    assert fallback and different_order
    print(f"{len(laws)} laws, {comparisons} path probability comparisons")


def ceildiv(a, b):
    return (a + b - 1) // b


def check_parameters():
    """Use binary logarithms of the powers. sqrt(d) is integral in these tests."""
    A = 10 ** 16
    logs = range(100, 514, 2)
    for k in logs:
        d = 1 << k
        q = d + 1
        h = k + 1
        T = A * d * (1 << (k // 2)) * (k + 1)
        X = A * d ** 2  # log(1/xi)
        L = ceildiv(1000 * X, T)
        b = ceildiv(10 ** 7 * X * d, T)
        g = 10 ** 7 * (k + 1)
        D = 12 * d
        assert 2 * 128 * D * q * (1 << h) < d ** 8
        assert g * (2 + 2 * b * (1 + 8 * k)) <= T
        assert T * b > (D + 1).bit_length() + 5000000 * d * X + 8 * k * b + 1
        assert 2 * h * (10 * T + 1) + T + 1 <= 25 * T * h
        assert 100 * h < g
        assert 25 * T * h * (L + g) <= X * g
        assert 2 * (2 + k) <= T and T * L >= 1000 * X
        assert X >= 20 * q * (D + 10 ** 7 * d)
        assert 198 * (256 - 12) * 10 - 2 * 256 * 10 > 198 * 256 * 9
        assert D * (4 + 604 * X) <= 8000 * d * X
        assert 4 * q < X
        assert d * (1 + 8 * k) <= T
        assert min(9 * T - 2, 3 * X + 3, 50 * T * h) > 3 * T + 2
    print(f"{len(logs)} dyadic parameter choices")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_graphs()
    check_neutralization()
    check_parameters()

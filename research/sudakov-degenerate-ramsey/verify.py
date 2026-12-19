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


def fixed_layers(adj, cutoff, K):
    """Compare simultaneous updates of nested sets with local rank constraints."""
    universe = set(range(len(adj)))
    d = max(1, order(adj, universe)[1]) if len(adj) <= 20 else 1
    # The large examples below are trees.
    if len(adj) > 20:
        remaining = set(universe)
        while remaining:
            leaves = {v for v in remaining if len(adj[v] & remaining) <= 1}
            assert leaves
            remaining -= leaves
    sets = [universe]
    for _ in range(50):
        updated = [universe]
        for i in range(1, len(sets) + 1):
            seed = {v for v in universe if len(adj[v] & sets[i - 1]) > cutoff}
            if i + K < len(sets):
                for v in sets[i + K]:
                    seed.update(adj[v])
            result = close(adj, universe, seed, d)
            assert result <= updated[-1]
            assert i >= len(sets) or sets[i] <= result
            if not result:
                break
            updated.append(result)
        if updated == sets:
            break
        sets = updated
    else:
        raise AssertionError("The nested sets did not stabilize.")
    # A vertex of rank t is in exactly the sets numbered 0 through t.
    rank = [0] * len(adj)
    for _ in range(50):
        new = rank.copy()
        for v in universe:
            seq = sorted((rank[u] for u in adj[v]), reverse=True)
            if len(seq) > cutoff:
                new[v] = max(new[v], seq[cutoff] + 1)
            if len(seq) >= 4 * d:
                new[v] = max(new[v], seq[4 * d - 1])
            if seq:
                new[v] = max(new[v], seq[0] - K)
        if rank == new:
            break
        rank = new
    else:
        raise AssertionError("The local ranks did not stabilize.")
    assert sets == [{v for v in universe if rank[v] >= i}
                    for i in range(max(rank) + 1)]
    for v in universe:
        assert sum(rank[u] >= rank[v] for u in adj[v]) <= cutoff
        assert sum(rank[u] > rank[v] for u in adj[v]) < 4 * d
        assert all(abs(rank[u] - rank[v]) <= K for u in adj[v])
    return rank


def check_layers():
    comparisons = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            adj = graph(n, [e for i, e in enumerate(pairs) if bits >> i & 1])
            width = max(1, order(adj, range(n))[1])
            for K in (1, 2):
                fixed_layers(adj, width, K)
                comparisons += 1

    # Every internal node of the rooted tree gets an additional leaf.
    for degree, height in ((3, 6), (5, 4), (9, 3)):
        internal = (degree ** height - 1) // (degree - 1)
        n = 1 + degree * internal
        edges = [((i - 1) // degree, i) for i in range(1, n)]
        edges.extend((i, n + i) for i in range(internal))
        adj = graph(n + internal, edges)
        for K in (1, 2, 3, height):
            rank = fixed_layers(adj, degree - 1, K)
            assert rank[0] == height
            assert rank[n] == max(0, height - K)
            comparisons += 1
    print(f"{comparisons} comparisons of nested sets with local ranks")


def check_layer_parameters():
    cases = 0
    for h in range(10, 81, 5):
        d = (1 << h) - 1
        for x in (h, h ** 2, d, d * h, d * h ** 3, d ** 2, d ** 4):
            for rule in ("A", "B"):
                if rule == "A":
                    # Use dyadic upper approximations to the roots in A and B.
                    power = 1 << ceildiv((d * x * x).bit_length(), 3)
                    T = 10 ** 8 * (d * h + power)
                    Z = x + T
                    J = ceildiv(2 * x, T)
                    b = ceildiv(10 ** 4 * d * Z, T)
                    assert 2 * J * (2 + 2 * b) <= T
                    assert (4 * d + 1).bit_length() + 1000 * d * Z + b + 1 < T * b
                else:
                    power = 1 << ceildiv((d * x).bit_length(), 2)
                    T = 10 ** 16 * (d * h ** 3 + h * power)
                    Z = x + T * h
                    K = ceildiv(8 * x, T)
                    g = 10 ** 7 * h
                    b = ceildiv(10 ** 4 * d * Z, T)
                    assert g * (2 + 2 * b * (1 + 8 * h)) <= T
                    assert (4 * d + 1).bit_length() + 1000 * d * Z + 8 * h * b + 1 < T * b
                    assert 25 * T * h * (2 * g + K) <= 100 * Z * g
                    assert 8 * x <= K * T
                assert x + 4 * T < 100 * Z
                cases += 1
    print(f"{cases} parameter tests for the layer estimates")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_graphs()
    check_neutralization()
    check_parameters()
    check_layers()
    check_layer_parameters()

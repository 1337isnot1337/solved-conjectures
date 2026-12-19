"""Compare top coefficients, freely prescribed stars and physical flows on small graphs."""

from itertools import combinations, product


def fourier(values):
    """Unnormalized sign-cube transform over F3; the common scale cancels in ratios."""
    transformed = list(values)
    step = 1
    while step < len(values):
        for start in range(0, len(values), 2 * step):
            for i in range(start, start + step):
                a, b = transformed[i], transformed[i + step]
                transformed[i], transformed[i + step] = (a + b) % 3, (a - b) % 3
        step *= 2
    return transformed


def divergence(edges, order, mask):
    out = [0] * order
    for i, (u, v) in enumerate(edges):
        sign = -1 if mask & (1 << i) else 1
        out[u] += sign
        out[v] -= sign
    return tuple(out)


def connected_by(edges, start, end):
    reached = {start}
    while True:
        larger = reached.copy()
        for x, y in edges:
            if x in reached or y in reached:
                larger.update((x, y))
        if larger == reached:
            return end in reached
        reached = larger


def star_pack(edges, mask, sites):
    """Find a largest edge-disjoint collection of two-edge stars at distinct centers."""
    options = []
    for v in sites:
        free = [1 << i for i, pair in enumerate(edges) if mask & (1 << i) and v in pair]
        for a, b in combinations(free, 2):
            options.append((v, a | b))
    best = []
    for k in range(1, len(sites) + 1):
        found = False
        for choice in combinations(options, k):
            if len({v for v, _ in choice}) == k and sum(m for _, m in choice) == union_masks(choice):
                best, found = choice, True
                break
        if not found:
            break
    return best


def union_masks(choice):
    total = 0
    for _, mask in choice:
        total |= mask
    return total


def check(name, order, edges, ports, contracted=None, min_patterns=1):
    target = tuple(-x for x in ports)
    all_mask = (1 << len(edges)) - 1
    divs = [divergence(edges, order, x) for x in range(all_mask + 1)]
    actual = [x for x, row in enumerate(divs) if all((d - b) % 3 == 0 for d, b in zip(row, target))]
    assert actual
    patterns = {tuple(d + p > 0 for d, p in zip(divs[x], ports)) for x in actual}
    assert len(patterns) >= min_patterns
    if contracted is not None:
        u, v = contracted
        quotient = [x for x, row in enumerate(divs)
                    if all((d - b) % 3 == 0 for j, (d, b) in enumerate(zip(row, target)) if j not in (u, v))
                    and (row[u] + row[v] - target[u] - target[v]) % 3 == 0]
        assert actual == quotient
    indicator = [0] * (all_mask + 1)
    for x in actual:
        indicator[x] = 1
    coef = fourier(indicator)
    degree = max(i.bit_count() for i, a in enumerate(coef) if a)
    supports = [i for i, a in enumerate(coef) if a and i.bit_count() == degree]
    assert degree <= 2 * (order - 1 - (contracted is not None))

    sites = [v for v in range(order) if v not in (contracted or ())]
    best, pivots, signed_fibers = [], 0, 0
    for B in supports:
        C = all_mask ^ B
        weighted = {}
        first_moments = {}
        for x in actual:
            free = C & x
            sign = (-1)**((B & x).bit_count())
            weighted[free] = weighted.get(free, 0) + sign
            if contracted:
                for b in range(len(edges)):
                    if B & (1 << b):
                        key = (free, b)
                        first_moments[key] = first_moments.get(key, 0) + sign * (-1 if x & (1 << b) else 1)
        assert len(weighted) == 2**C.bit_count()
        assert {a % 3 for a in weighted.values()} == {coef[B] * pow(2, -C.bit_count(), 3) % 3}
        signed_fibers += len(weighted)
        for f, (u, v) in enumerate(edges):
            if C & (1 << f):
                exchange = [pair for b, pair in enumerate(edges)
                            if B & (1 << b) and coef[B ^ (1 << b) ^ (1 << f)]]
                assert connected_by(exchange, u, v)
                pivots += 1
        if contracted:
            assert not connected_by([pair for f, pair in enumerate(edges) if C & (1 << f)], *contracted)
            for (free, b), num in first_moments.items():
                predicted = sum(coef[B ^ (1 << b) ^ (1 << f)] * (-1 if free & (1 << f) else 1)
                                for f in range(len(edges)) if C & (1 << f))
                assert (num * coef[B] - predicted * weighted[free]) % 3 == 0
        if contracted is None:
            pack = star_pack(edges, C, sites)
            if len(pack) > len(best):
                best = pack
    if contracted is None:
        sign_lists = {tuple(divs[x][v] + ports[v] > 0 for v, _ in best) for x in actual}
        assert len(sign_lists) == 2**len(best)
    print(f"{name}: {len(actual)} orientations, degree {degree}, {len(supports)} top terms, "
          f"{signed_fibers} signed fibers, {pivots} exchange paths, {len(best)} star centers")
    return len(supports), signed_fibers, pivots


if __name__ == "__main__":
    complete = list(combinations(range(6), 2))
    results = [check("K6", 6, complete, (0,) * 6)]
    cut = [(x, y) for x, y in complete if (x, y) not in [(0, 1), (2, 3)]]
    for signs in product((-1, 1), repeat=4):
        if sum(signs) == 0:
            results.append(check(f"four-port K6 {signs}", 6, cut, signs + (0, 0)))
    five_port = list(combinations(range(5), 2))
    for signs in product((-1, 1), repeat=5):
        if abs(sum(signs)) == 3:
            results.append(check(f"five-port K5 {signs}", 5, five_port, signs, min_patterns=2))
    # K4 is cubic. Its puncture and its contraction have precisely the same full flows;
    # the indicator, pivot paths and conditional-moment identity apply in every degree.
    puncture = [pair for pair in combinations(range(4), 2) if pair != (0, 1)]
    results.append(check("K4 puncture", 4, puncture, (0,) * 4, contracted=(0, 1)))
    terms, fibers, paths = map(sum, zip(*results))
    print(f"Across {len(results)} sections: {terms} top terms, {fibers} signed fibers, {paths} exchange paths")

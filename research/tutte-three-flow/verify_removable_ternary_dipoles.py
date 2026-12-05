"""Check physical matching deletions and the two evaluations of the dipole tensor."""

from collections import Counter
from itertools import combinations, product
from random import Random


def vectors(size):
    return product(range(3), repeat=size)


def dot(left, right):
    return sum(x * y for x, y in zip(left, right)) % 3


def physical_tensor(n, edges, matching):
    counts = Counter()
    for currents in product((-1, 1), repeat=len(edges)):
        divergence = [0] * n
        for (u, v), current in zip(edges, currents):
            divergence[u] += current
            divergence[v] -= current
        boundary = tuple(divergence[u] % 3 for u, _ in matching)
        expected = [0] * n
        for (u, v), current in zip(matching, boundary):
            expected[u] = current
            expected[v] = -current
        if all((x - y) % 3 == 0 for x, y in zip(divergence, expected)):
            counts[boundary] += 1
    return counts


def color_transform(n, edges, matching):
    sums = Counter()
    for colors in vectors(n):
        differing = sum(colors[u] != colors[v] for u, v in edges)
        label = tuple((colors[u] - colors[v]) % 3 for u, v in matching)
        sums[label] += (-1) ** differing * 2 ** (len(edges) - differing)
    denominator = 3 ** (n - len(matching))
    assert all(value % denominator == 0 for value in sums.values())
    return {label: value // denominator for label, value in sums.items()}


def fourier(counts, labels):
    result = {}
    for label in labels:
        orthogonal = sum(value for b, value in counts.items() if dot(label, b) == 0)
        twice = 3 * orthogonal - sum(counts.values())
        assert twice % 2 == 0
        result[label] = twice // 2
    return result


def check_tensor(n):
    edges = list(combinations(range(n), 2))
    matching = [(u, u + 1) for u in range(0, n, 2)]
    residual = [edge for edge in edges if edge not in matching]
    r = len(matching)
    zero = (0,) * r
    labels = list(vectors(r))
    f = physical_tensor(n, edges, matching)
    h = physical_tensor(n, residual, matching)
    signs = list(product((-1, 1), repeat=r))
    fhat = fourier(f, labels)
    hhat = fourier(h, labels)
    assert color_transform(n, edges, matching) == fhat
    lower = 2 ** (len(edges) - 2 * n + 2)
    negative = []
    for label in labels:
        weight = sum(x != 0 for x in label)
        assert f[label] == sum(h[tuple((x - y) % 3 for x, y in zip(label, sign))]
                               for sign in signs)
        assert fhat[label] == (-1) ** weight * 2 ** (r - weight) * hhat[label]
        assert abs(fhat[label]) * 2 ** weight <= fhat[zero]
        if fhat[label] < 0:
            negative.append(label)
        if label != zero:
            assert f[label] >= lower
        assert 2 * 3 ** (r - 1) * (f[zero] - f[label]) == sum(
            value for freq, value in fhat.items() if dot(freq, label) != 0
        )
    negative_numer = sum(2 ** sum(x == 0 for x in label) for label in negative)
    if f[zero] == 0:
        assert negative_numer >= 2 ** r
        assert all(any(dot(b, label) != 0 for label in negative)
                   for b in labels if b != zero)
    for size in range(1, r + 1):
        for removed in combinations(matching, size):
            kept = [edge for edge in edges if edge not in removed]
            assert physical_tensor(n, kept, [])[()] > 0
    print(f"K{n}: {3**r - 1} nonzero dipoles, smallest populated fiber "
          f"{min(f.values())}, zero-divergence count {f[zero]}, "
          f"{len(negative)} negative labels, weighted mass {negative_numer}/{2**r}")


def test_deletions(n, edges, simple, rng):
    """Greedy deletion in different orders, using all physical cuts."""
    cuts = [sum(1 << i for i, (u, v) in enumerate(edges)
                if ((shore >> u) ^ (shore >> v)) & 1)
            for shore in range(1, 1 << (n - 1))]
    assert min(cut.bit_count() for cut in cuts) >= 4
    assert all(sum(v in edge for edge in edges) == 5 for v in range(n))
    assert len(set(edges)) == len(edges) or not simple
    sizes = set()
    all_edges = (1 << len(edges)) - 1
    for _ in range(16):
        order = list(range(len(edges)))
        rng.shuffle(order)
        kept = all_edges
        for index in order:
            rest = kept ^ (1 << index)
            if all((cut & rest).bit_count() >= 4 for cut in cuts):
                kept = rest
        removed = [edge for i, edge in enumerate(edges) if not (kept >> i) & 1]
        assert len({u for edge in removed for u in edge}) == 2 * len(removed)
        assert (5 if simple else 6) * len(removed) >= n + 4
        for index in order:
            if (kept >> index) & 1:
                rest = kept ^ (1 << index)
                assert min((cut & rest).bit_count() for cut in cuts) == 3
        sizes.add(len(removed))
    return sorted(sizes)


def check_deletion_bounds():
    rng = Random(375)
    graphs = [(2, [(0, 1)] * 5, False)]
    for n in (6, 8, 10, 12):
        graph = {tuple(sorted((u, (u + step) % n)))
                 for u in range(n) for step in (1, 2, n // 2)}
        graphs.append((n, sorted(graph), True))
    graphs.append((10, [(i, j) for i in range(5) for j in range(5, 10)], True))
    for n, edges, simple in graphs:
        sizes = test_deletions(n, edges, simple, rng)
        print(f"{n} sites, {len(edges)} edges: maximal deletion sizes {sizes}")


if __name__ == "__main__":
    check_tensor(4)
    check_tensor(6)
    check_deletion_bounds()

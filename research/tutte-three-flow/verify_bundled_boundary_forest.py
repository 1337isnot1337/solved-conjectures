"""Check labelled bundled-contact closure and exact ternary support before and after contraction."""

from collections import Counter
from itertools import product
from random import Random

from tensor_sections import components, count


def contains_cycle(sites, edges):
    return any(edge_count >= len(part) for part, edge_count in components(sites, edges))


def absorb(n, edges, ports, descending=False):
    q = len(ports)
    sites = set(range(n + q))
    augmented = list(edges) + [(u, n + i) for i, u in enumerate(ports)]
    degrees = Counter(v for pair in augmented for v in pair)
    assert all(degrees[v] == 5 for v in range(n))
    absorbed = set(range(n, n + q))
    while True:
        remainder = sites - absorbed
        # Each physical cut edge counts once, including repeated incidences at an owner.
        owners = Counter()
        for u, v in augmented:
            if (u in remainder) != (v in remainder):
                owners[u if u in remainder else v] += 1
        candidates = sorted((v for v in owners if owners[v] >= 2), reverse=descending)
        j = len(absorbed) - q
        b = sum(owners.values())
        assert b <= q + j
        if contains_cycle(absorbed, augmented):
            assert j <= q and b <= 2 * q
            physical_cut = sum((u in remainder) != (v in remainder) for u, v in edges)
            assert physical_cut <= b
            if contains_cycle(remainder, edges):
                return "narrow cyclic cut", remainder
            c = len(components(remainder, edges))
            assert 3 * len(remainder) + 2 * c == b
            assert 3 * n <= 5 * q
            return "small order", remainder
        assert j <= q - 1
        if not candidates:
            assert all(degrees[v] - owners[v] >= 4 for v in remainder)
            parts = components(remainder, edges)
            assert all(edge_count >= len(part) for part, edge_count in parts)
            if len(parts) > 1:
                return "narrow cyclic cut", remainder
            return "single bulk" if parts else "small order", remainder
        v = candidates[0]
        assert b + 5 - 2 * owners[v] <= b + 1
        absorbed.add(v)


def compare_words(n, edges, ports):
    outcome, bulk = absorb(n, edges, ports)
    assert outcome == "single bulk"
    retained = sorted(set(range(n)) - bulk)
    mapping = {v: i for i, v in enumerate(retained)}
    hub = len(retained)
    mapping.update({v: hub for v in bulk})
    quotient_edges = [(mapping[u], mapping[v]) for u, v in edges
                      if mapping[u] != mapping[v]]
    quotient_ports = [mapping[v] for v in ports]
    _, original = count(n, edges, ports=ports)
    _, after = count(hub + 1, quotient_edges, ports=quotient_ports)
    assert original.keys() == after.keys()
    assert any(original[word] != after[word] for word in original)
    return original


def physical_examples():
    # No vertex-disjoint cycles are possible here: every cycle avoiding
    # the bundled owner uses two sites of the doubled triangle.
    triangle = [(0, 1), (1, 2), (2, 0)] * 2
    edges = triangle + [(3, v) for v in range(3)]
    for mask in range(1 << 4):
        shore = {v for v in range(4) if mask & (1 << v)}
        assert not (contains_cycle(shore, edges) and contains_cycle(set(range(4)) - shore, edges))
    assert 3 * 4 > 5 * 2
    assert len(compare_words(4, edges, (3, 3))) == 2

    # K5 realizes every balanced demand on its five distinct contacts.
    # The attached peripheral vertex can nevertheless reject an original word.
    clique = [(u, v) for v in range(5) for u in range(v)]
    words = compare_words(6, clique + [(4, 5)], (5, 5, 5, 5, 0, 1, 2, 3))
    balanced = {w for w in product((-1, 1), repeat=8) if sum(w) % 3 == 0}
    assert len(balanced) == 86
    assert set(words) == {w for w in balanced if sum(w[:4]) % 3}
    return len(words), len(balanced) - len(words)


def short_cycle_reduction():
    # Fusing hub--site 1 creates parallel wires to 2, then to 3.
    edges = [(0, 1), (0, 1), (1, 2), (0, 2), (2, 3), (0, 3)]
    ports = (1, 1, 2, 2, 3, 3, 3)
    _, supported = count(4, edges, ports=ports)
    _, contracted = count(1, [], ports=[0] * len(ports))
    assert supported.keys() == contracted.keys()
    assert len(supported) == 42

    # Every forest attachment has at most one wire from a site to the hub
    # after parallel pairs are fused. Enumerate rooted forest degree counts.
    count_profiles = 0
    for m in range(1, 50):
        for c in range(1, m + 1):
            for t in range(m + 1):
                p = 3 * m + 2 * c - t
                assert m + 1 <= p // 2
                count_profiles += 1
    return count_profiles


def check_cluster_distance():
    # u and the hub have one common wire and four length-two paths between them.
    # Use the independent site equations, retaining the actual current on that wire.
    leaves = [(1, 1, -1)] * 2 + [(-1, -1, 1)] * 2
    options = [[(u, h) for u, h in product((-1, 1), repeat=2)
                if (sum(port) + u + h) % 3 == 0] for port in leaves]
    assert all(len(choices) == 1 for choices in options)
    assert sum(sum(port) for port in leaves) % 3 == 0
    assert not any((central - sum(u for u, h in selection)) % 3 == 0
                   for selection in product(*options) for central in (-1, 1))


def check_closures():
    rng = Random(375)
    outcomes = Counter()
    for n in (4, 6, 8, 10, 16):
        for _ in range(40):
            cycle = [(v, (v + 1) % n) for v in range(n)]
            matching_edges = []
            for _ in range(3):
                order = list(range(n))
                rng.shuffle(order)
                matching_edges.extend(zip(order[::2], order[1::2]))
            rng.shuffle(matching_edges)
            cut = rng.randrange(1, len(matching_edges))
            ports = [v for pair in matching_edges[:cut] for v in pair]
            edges = cycle + matching_edges[cut:]
            for descending in (False, True):
                outcome, _ = absorb(n, edges, ports, descending)
                outcomes[outcome] += 1
    assert set(outcomes) == {"narrow cyclic cut", "small order", "single bulk"}
    return outcomes


if __name__ == "__main__":
    check_cluster_distance()
    supported, rejected = physical_examples()
    print(f"Parallel-pair contractions preserve 42 words; {short_cycle_reduction()} forest degree profiles")
    print(f"Two 2-port words lift; on eight ports {supported} balanced words lift and {rejected} fail")
    print(f"Closure witnesses in both insertion orders: {dict(check_closures())}")

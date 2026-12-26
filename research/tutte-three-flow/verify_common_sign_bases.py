"""Check sign bases, puncture exchanges and their physical bond certificates."""

from collections import Counter, deque
from functools import lru_cache
from itertools import combinations


def subsets_of_size(n, k):
    for vertices in combinations(range(n), k):
        yield sum(1 << v for v in vertices)


def signs(n, mask):
    return tuple(1 if mask & (1 << v) else -1 for v in range(n))


def divergence(n, arcs):
    result = [0] * n
    for u, v in arcs:
        result[u] += 1
        result[v] -= 1
    return tuple(result)


def directions(edges):
    """Independently enumerate all physical orientations."""
    for mask in range(1 << len(edges)):
        yield tuple((v, u) if mask & (1 << j) else (u, v)
                    for j, (u, v) in enumerate(edges))


@lru_cache(maxsize=None)
def sign_bases(n, edges):
    masks = set()
    for arcs in directions(edges):
        div = divergence(n, arcs)
        if all(abs(a) == 1 for a in div):
            masks.add(sum(1 << v for v in range(n) if div[v] == 1))
    return masks


def physical_edges(arcs):
    return tuple(sorted(tuple(sorted(edge)) for edge in arcs))


def subflow(n, arcs, demand):
    """A zero-one subflow at a specified integer divergence, or None."""
    source, sink = n, n + 1
    tails = [u for u, _ in arcs]
    heads = [v for _, v in arcs]
    caps = [1] * len(arcs)
    for v, b in enumerate(demand):
        if b:
            tails.append(source if b > 0 else v)
            heads.append(v if b > 0 else sink)
            caps.append(abs(b))
    adjacent = [[] for _ in range(n + 2)]
    amounts = [0] * len(caps)
    for i, (u, v) in enumerate(zip(tails, heads)):
        adjacent[u].append((i, 1, v))
        adjacent[v].append((i, -1, u))
    sent = 0
    while True:
        queue = deque([source])
        previous = {source: None}
        while queue and sink not in previous:
            u = queue.popleft()
            for i, step, v in adjacent[u]:
                if v not in previous and 0 <= amounts[i] + step <= caps[i]:
                    previous[v] = (u, i, step)
                    queue.append(v)
        if sink not in previous:
            break
        v = sink
        while v != source:
            u, i, step = previous[v]
            amounts[i] += step
            v = u
        sent += 1
    if sent != sum(x for x in demand if x > 0):
        return None
    chosen = tuple(edge for edge, amount in zip(arcs, amounts) if amount)
    assert divergence(n, chosen) == tuple(demand)
    return chosen


def connected(mask, edges):
    seen = mask & -mask
    while True:
        expanded = seen
        for u, v in edges:
            edge = (1 << u) | (1 << v)
            if edge & seen and edge & ~mask == 0:
                expanded |= edge
        if seen == expanded:
            return seen == mask
        seen = expanded


def physical_bonds(n, edges):
    all_sites = (1 << n) - 1
    return [s for s in range(1, all_sites)
            if connected(s, edges) and connected(all_sites ^ s, edges)]


def width(edges, s):
    return sum(((s >> u) ^ (s >> v)) & 1 for u, v in edges)


def sign_sum(positive, shore):
    return 2 * (positive & shore).bit_count() - shore.bit_count()


def split_puncture(n, orientation, u, v):
    raw = divergence(n, orientation)
    assert raw[u] == raw[v] == 0
    b = (1 << u) | sum(1 << x for x in range(n) if raw[x] == 3)
    c = b ^ (1 << u) ^ (1 << v)
    third = subflow(n, orientation, signs(n, c))
    assert third is not None
    third_edges = set(third)
    remainder = tuple(edge for edge in orientation if edge not in third_edges) + ((u, v),)
    first = subflow(n, remainder, signs(n, b))
    assert first is not None
    first_edges = set(first)
    second = tuple(edge for edge in remainder if edge not in first_edges)
    if (u, v) in second:
        first, second = second, first
    assert divergence(n, second) == signs(n, b)
    return b, c, (first, second, third)


def check_coloring(n, signed_factors, starts, bonds):
    all_sites = (1 << n) - 1
    candidates = list(subsets_of_size(n, n // 2))
    families = []
    for arcs, start in zip(signed_factors, starts):
        edges = physical_edges(arcs)
        bases = sign_bases(n, edges)
        assert start in bases
        assert {b ^ all_sites for b in bases} == bases
        accepted = {b for b in candidates
                    if all(abs(sign_sum(b, s)) <= width(edges, s) for s in bonds)}
        assert accepted == bases
        for b in candidates:
            demand = [(a - target) // 2
                      for a, target in zip(signs(n, start), signs(n, b))]
            assert (subflow(n, arcs, demand) is not None) == (b in bases)
        families.append(bases)
    return families


def check_puncture(n, edges, puncture):
    h = tuple(e for e in edges if e != puncture)
    bonds = physical_bonds(n, edges)
    assert min(width(h, s) for s in range(1, (1 << n) - 1)) >= 3
    configurations = rejected = both_rejected = 0
    common_sizes = Counter()
    for orientation in directions(h):
        if any(x % 3 for x in divergence(n, orientation)):
            continue
        for u, v in (puncture, puncture[::-1]):
            b, c, factors = split_puncture(n, orientation, u, v)
            assert physical_edges(sum(factors, ())) == physical_edges(edges)
            families = check_coloring(n, factors, (b, b, c), bonds)
            common_sizes[len(set.intersection(*families))] += 1
            assert c in families[0] and b in families[0] and (u, v) in factors[0]
            # Remove the opposite defects with two directed mixed-color paths.
            mixed = factors[1] + tuple((y, x) for x, y in factors[2])
            twice = tuple(2 * ((x == u) - (x == v)) for x in range(n))
            assert subflow(n, mixed, twice) is not None
            failures = 0
            for i, proposed, reference, source, target in (
                    (2, b, c, u, v), (1, c, b, v, u)):
                bad = [s for s in bonds if sign_sum(proposed, s) > width(factors[i], s)]
                assert bool(bad) == (proposed not in families[i])
                for s in bad:
                    wi = width(factors[i], s)
                    assert (s >> source) & 1 and not ((s >> target) & 1)
                    assert sign_sum(reference, s) == wi
                    assert sign_sum(proposed, s) == wi + 2
                    assert all(width(other, s) >= wi + 2
                               for j, other in enumerate(factors) if j != i)
                failures += bool(bad)
            configurations += 1
            rejected += failures
            both_rejected += failures == 2
    assert configurations > 0
    return configurations, rejected, both_rejected, common_sizes


def check_two_cliques():
    n = 8
    cycle = tuple((i, (i + 1) % n) for i in range(n))
    third = tuple(combinations(range(0, n, 2), 2)) + tuple(combinations(range(1, n, 2), 2))
    factors = (cycle[::2], cycle[1::2], third)
    edges = physical_edges(sum(factors, ()))
    bonds = physical_bonds(n, edges)
    assert min(width(edges, s) for s in bonds) >= 4
    families = [sign_bases(n, physical_edges(f)) for f in factors]
    assert families[0] & families[1] == {0b01010101, 0b10101010}
    assert not set.intersection(*families)
    # Construct an orientation of the full graph by reversing reference arcs.
    initial = divergence(n, edges)
    for b in subsets_of_size(n, n // 2):
        target = tuple(3 * x for x in signs(n, b))
        change = tuple((x - y) // 2 for x, y in zip(initial, target))
        chosen = subflow(n, edges, change)
        if chosen is not None:
            reverse = set(chosen)
            actual = tuple((v, u) if (u, v) in reverse else (u, v) for u, v in edges)
            assert divergence(n, actual) == target
            return len(bonds) // 2
    raise AssertionError("the two-clique graph should admit a ternary orientation")


if __name__ == "__main__":
    cases, direct_rejections, double_rejections, histogram = check_puncture(
        6, tuple(combinations(range(6), 2)), (0, 1))
    assert (cases, direct_rejections, double_rejections) == (144, 288, 144)
    assert histogram == {0: 12, 2: 72, 4: 60}
    print(f"K6: {cases} ordered puncture constructions, {direct_rejections} "
          f"rejected direct repairs, {double_rejections} rejected on both sides")
    print(f"Numbers of common bases per constructed coloring: {dict(sorted(histogram.items()))}")
    print(f"Two cliques with an alternating cycle: {check_two_cliques()} physical bonds, "
          "incompatible Klein coloring and a certified ternary flow")

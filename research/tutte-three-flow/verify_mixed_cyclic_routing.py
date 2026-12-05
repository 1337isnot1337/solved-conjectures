"""Compare cyclic-shore inequalities with every admissible mixed orientation."""

from collections import Counter
from itertools import combinations


def components(vertices, edges):
    left = set(vertices)
    result = []
    while left:
        piece = {left.pop()}
        old_size = 0
        while old_size != len(piece):
            old_size = len(piece)
            for u, v in edges:
                if u in piece and v in left:
                    left.remove(v)
                    piece.add(v)
                if v in piece and u in left:
                    left.remove(u)
                    piece.add(u)
        result.append(piece)
    return result


def check(n, edges):
    sites = set(range(n))
    degrees = Counter(v for edge in edges for v in edge)
    cubic = {v for v in sites if degrees[v] == 3}
    if (not cubic or any(degrees[v] < 2 or degrees[v] % 2 and v not in cubic for v in sites)
            or len(components(sites, edges)) != 1):
        return Counter()
    even = sites - cubic
    cubics = sum(1 << v for v in cubic)
    even_quota = sum(degrees[v] // 2 for v in even)
    prescribed = {k: set() for k in range(1 << n)
                  if k & ~cubics == 0 and (k.bit_count() + even_quota - len(edges)) % 2 == 0}
    for word in range(1 << len(edges)):
        indeg = [0] * n
        for i, edge in enumerate(edges):
            indeg[edge[(word >> i) & 1]] += 1
        if any(indeg[v] * 2 != degrees[v] for v in even):
            continue
        parity = sum((indeg[v] % 2) << v for v in cubic)
        nonextreme = sum((indeg[v] in (1, 2)) << v for v in cubic)
        prescribed[parity].add(nonextreme)
    for masks in prescribed.values():
        for v in cubic:
            masks.update(k & ~(1 << v) for k in tuple(masks))
    robust = set.intersection(*prescribed.values())

    cut_tests = []
    width = float('inf')
    for W in range(1 << n):
        inside = {v for v in sites if W & (1 << v)}
        outside = sites - inside
        cut = sum((u in inside) != (v in inside) for u, v in edges)
        exterior = components(outside, edges)
        def cyclic(piece):
            return sum(u in piece and v in piece for u, v in edges) >= len(piece)
        if any(cyclic(c) for c in exterior) and any(cyclic(c) for c in components(inside, edges)):
            width = min(width, cut)
        if all(c & cubic and cyclic(c) for c in exterior):
            cut_tests.append((W & cubics, cut, len(exterior)))
    # Enumerate injective slot assignments independently of the cut formula.
    coforests = set()
    for removed in range(1 << len(edges)):
        kept = [e for i, e in enumerate(edges) if not removed & (1 << i)]
        if len(components(sites, kept)) == 1:
            coforests.add(removed)
    incident = {v: [1 << i for i, e in enumerate(edges) if v in e] for v in sites}
    def claim(masks, v):
        return {m | edge for m in masks for edge in incident[v]
                if not m & edge and m | edge in coforests}

    compulsory = {0}
    for v in even:
        for _ in range(degrees[v] // 2 - 1):
            compulsory = claim(compulsory, v)
    elective = {0: compulsory}
    bridgeless = all(1 << i in coforests for i in range(len(edges)))
    stats = Counter(graphs=1, prescriptions=len(prescribed))
    for protected in range(1 << n):
        if protected & ~cubics:
            continue
        if protected:
            one = protected & -protected
            elective[protected] = claim(elective[protected ^ one], one.bit_length() - 1)
        assert bool(elective[protected]) == (protected in robust)
        a = protected.bit_count()
        b = len(cubic) - a
        bad = [k for mask, d, k in cut_tests
               if d + mask.bit_count() - 2 * (mask & protected).bit_count() < 2*k - 2]
        assert (not bad) == (protected in robust), (edges, protected, bad)
        if width >= 2 and a <= width + 1:
            assert (not bad) == (b >= a - 2)
        if width >= 2 and a < 2 * width:
            assert not any(k >= 2 for k in bad)
        stats['protected sets'] += 1
        if bad:
            stats['failed sets'] += 1
    if bridgeless:
        def pairings(pool):
            if not pool:
                yield ()
                return
            u, *others = pool
            yield from pairings(others)
            for i, v in enumerate(others):
                for tail in pairings(others[:i] + others[i+1:]):
                    yield ((u, v),) + tail

        for X in elective:
            rank = max((X & mask).bit_count() for mask in robust)
            nX = X.bit_count()
            assert rank >= min(nX, (nX + 1)//2 + 1)
        for fixed in robust:
            if fixed.bit_count() > 3:
                continue
            possible = [solution for solution in robust if solution & fixed == fixed]
            for pairs in pairings([v for v in cubic if not (fixed >> v) & 1]):
                assert any(all(solution & ((1 << u) | (1 << v)) for u, v in pairs)
                           for solution in possible)
                stats['fixed-site and pair systems'] += 1
    return stats


def sharp_examples(p):
    # All three edges incident to a leaf meet the same hub. Its possible
    # indegrees are therefore independent before fixing the hub quota.
    def hub_inputs(parities, protected):
        possible = {0}
        for parity in parities:
            choices = [1 if parity else 2] if protected else [parity, parity + 2]
            possible = {x + 3 - i for x in possible for i in choices}
        return possible

    first = hub_inputs([1] * (p + 2), True)
    outer = hub_inputs([1] + [0] * (p - 1), False)
    assert not any((4*p + 6)//2 - i in first and 2*p - (p-i) in outer
                   for i in range(p+1))
    center = hub_inputs([1] * (2*p), True)
    # The two end hubs get the same parity prescription, independently.
    assert not any(4*p - i - j in center and 2*p - (p-i) in outer
                   and 2*p - (p-j) in outer
                   for i in range(p+1) for j in range(p+1))


if __name__ == '__main__':
    result = Counter()
    for n in range(3, 6):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if mask & (1 << i)]
            result.update(check(n, edges))

    fixtures = [
        (6, [(i, j) for i in range(3) for j in range(3, 6)]),
        (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
             (0, 3), (1, 4), (2, 5)]),
        (4, [(0, 0), (0, 1), (1, 2), (1, 2), (1, 3), (2, 3), (3, 3)]),
        (6, [(0, 1)] * 2 + [(1, 2), (2, 3), (2, 3), (3, 4), (4, 5), (4, 5), (5, 0)]),
        (7, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3),
             (3, 4), (4, 5), (5, 6), (6, 4), (5, 6)]),
    ]
    # Two four-site cubic blocks joined by a cut of two wires.
    clique = [e for e in combinations(range(4), 2) if e != (0, 1)]
    fixtures.append((8, clique + [(u + 4, v + 4) for u, v in clique] + [(0, 4), (1, 5)]))
    for n, edges in fixtures:
        result.update(check(n, edges))
    for p in range(2, 33):
        sharp_examples(p)
    print('62 sharp width examples checked by exact hub indegrees')
    assert result['failed sets']
    for label, total in sorted(result.items()):
        print(f'{total} {label}')

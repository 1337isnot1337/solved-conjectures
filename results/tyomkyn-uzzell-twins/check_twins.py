"""Finite checks for the twin-threshold proof. Standard library only."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product


def branch_inequalities():
    # Lower endpoints for t and u give conservative upper bounds for ratios.
    t = F(1224, 1000)
    u = F(1106, 1000)
    q = F(1, 3)
    assert t**2 < F(3, 2) and u**2 < t
    assert t * u > 1 + q
    assert q / t + 1 / t**2 < 1
    assert 4 * q / (t * u) < 1
    assert q + max(1 / u**2, q + F(4, 9)) < t
    assert 2 * q * F(3, 2) == 1
    assert 2 * F(1225, 1000) * q < 1
    assert F(1225, 1000) ** 2 > F(3, 2)
    for r, value in [(4, F(32, 27)), (5, F(125, 128)), (6, F(2592, 3125))]:
        x = F(1, r - 1)
        assert 2 * x * (1 + x) ** (r - 2) == value
    print("Branch ratios passed.")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def intersection_marks():
    # A four-edge in one part. For each of its vertices specify the nonempty
    # set of other parts where unavailable and the parts that have already
    # taken that vertex. Only the case of fewer than two marks needs work.
    possible = [
        (unavailable, taken)
        for unavailable in range(1, 8)
        for taken in range(8)
        if not unavailable & taken and (unavailable | taken).bit_count() <= 2
    ]
    patterns = 0
    for states in product(possible, repeat=4):
        primary = [(a | b).bit_count() - 1 for a, b in states]
        if sum(primary) >= 2:
            continue
        # A pair avoiding both the unavailable and the already taken
        # vertices of a part must be seen there. It is also seen by the
        # center. Thus at most one other part can remain on any pair.
        remaining = [7 ^ (a | b) for a, b in states]
        if any((x & y).bit_count() > 1 for x, y in combinations(remaining, 2)):
            continue
        patterns += 1
        assert sum(primary) == 1
        uncovered = [
            triple
            for triple in combinations(range(4), 3)
            if remaining[triple[0]] & remaining[triple[1]] & remaining[triple[2]]
        ]
        # Each such triple must acquire a secondary hit.
        assert uncovered
        assert all(any(primary[i] for i in triple) for triple in uncovered)
    assert patterns
    print("Four-edge patterns with fewer than two primary marks", patterns)


def residual_covers():
    # All antichains of triples and four-sets on five vertices. Extra marks
    # only help the bound, and a second primary can serve as a secondary.
    n = 5
    masks = range(1 << n)
    four = [x for x in masks if x.bit_count() == 4]
    triples = [x for x in masks if x.bit_count() == 3]
    meet = [sum(1 << c for c in masks if c & x) for x in masks]
    all_subsets = (1 << len(masks)) - 1
    powers = [3 ** (n - c.bit_count()) for c in masks]
    order = sorted(masks, key=int.bit_count)
    families = checked = 0
    for faces in range(1 << len(four)):
        top = [four[i] for i in bits(faces)]
        pool = [x for x in triples if all(x & y != x for y in top)]
        choices = []
        for primary in masks:
            if any(not primary & x for x in top):
                continue
            single = [x for x in top if (primary & x).bit_count() == 1]
            extra = min(y.bit_count() for y in masks if all(y & x for x in single))
            choices.append((primary, extra))
        for small in range(1 << len(pool)):
            families += 1
            lower = [pool[i] for i in bits(small)]
            covers = all_subsets
            for x in top + lower:
                covers &= meet[x]
            # A cover is minimal exactly when no single deletion works.
            total = sum(
                powers[c]
                for c in bits(covers)
                if all(not (covers >> (c ^ (1 << i))) & 1 for i in bits(c))
            )
            for primary, extra in choices:
                red_covers = all_subsets
                for x in lower:
                    if primary & x:
                        red_covers &= meet[x]
                tau = next(c.bit_count() for c in order if red_covers >> c & 1)
                exponent = 2 * (primary.bit_count() - tau) + extra
                # Fourth power of (7), clearing the common denominator 3**n.
                assert exponent >= 0
                assert total**4 * 2**exponent <= 3 ** (4 * n + exponent)
                checked += 1
    print("Residual antichains", families, "marked bounds", checked)


def ceil_log(n, base):
    m = 0
    while base**m < n:
        m += 1
    return m


def turan(n, r):
    a, b = divmod(n, r)
    return (n * n - (r - b) * a * a - b * (a + 1) ** 2) // 2


def build_graph(n, r):
    adj = [0] * n

    def join(x, y):
        assert x != y
        adj[x] |= 1 << y
        adj[y] |= 1 << x

    def clique(s):
        for x, y in combinations(s, 2):
            join(x, y)

    # Use the first h vertices outside. Each coordinate lists all possible
    # sets of outside neighbors of a vertex in its core part.
    choices = [[] for _ in range(r)]
    h = 0
    if r == 2:
        m = ceil_log(n, 2)
        for part in range(r):
            for _ in range(m):
                join(h, h + 1)
                choices[part].append(((h,), (h + 1,)))
                h += 2
        degree = m
    elif r == 3:
        m = ceil_log(n, 6)
        for _ in range(m):
            for a in range(3):
                clique(range(h, h + 3))
                choices[a].append(((h, h + 1), (h, h + 2), (h + 1, h + 2)))
                choices[(a + 1) % 3].append(((h,), (h + 1,)))
                choices[(a + 2) % 3].append(((h + 2,),))
                h += 3
        degree = 4 * m
    else:
        m = ceil_log(n, r - 1)
        for a in range(r):
            pivot = h
            h += 1
            choices[a].append(((pivot,),))
            for _ in range(m):
                labels = {b: h + i for i, b in enumerate(j for j in range(r) if j != a)}
                clique([pivot, *labels.values()])
                words = [
                    tuple(v for key, v in labels.items() if key != b) for b in labels
                ]
                choices[a].append(words)
                for b, word in zip(labels, words):
                    choices[b].append((word,))
                h += r - 1
        degree = 1 + r * (r - 2) * m

    parts = [list(range(h + a, n, r)) for a in range(r)]
    assert h < n
    for a, b in combinations(parts, 2):
        for x, y in product(a, b):
            join(x, y)
    for part, coords in zip(parts, choices):
        symbols = [range(len(c)) for c in coords]
        words = {tuple(0 for _ in coords): None}
        for j, options in enumerate(symbols):
            for k in options:
                words[tuple(k if i == j else 0 for i in range(len(coords)))] = None
        assert len(words) <= len(part)
        for w in product(*symbols):
            if len(words) == len(part):
                break
            words[w] = None
        assert len(words) == len(part)
        for x, w in zip(part, words):
            for coord, k in zip(coords, w):
                for y in coord[k]:
                    join(x, y)
            assert (adj[x] & ((1 << h) - 1)).bit_count() == degree
    capacity = turan(n, r) - turan(n - h, r) - (n - h) * degree
    return adj, h, capacity, join


def clique_search(adj):
    @lru_cache(maxsize=50000)
    def has_clique(mask, k):
        if k <= 1:
            return k == 0 or bool(mask)
        if mask.bit_count() < k:
            return False
        # Greedily partition the candidates into independent classes.
        # Any k-clique must meet what remains after k-1 classes.
        candidates = mask
        for _ in range(k - 1):
            available = candidates
            while available:
                v = available.bit_length() - 1
                candidates ^= 1 << v
                available &= candidates & ~adj[v]
            if not candidates:
                return False
        while candidates and mask.bit_count() >= k:
            bit = candidates & -candidates
            candidates ^= bit
            mask ^= bit
            if has_clique(mask & adj[bit.bit_length() - 1], k - 1):
                return True
        return False

    return has_clique


def cross_check_search():
    # Compare the pruned search with direct subset enumeration.
    n = 5
    edges = list(combinations(range(n), 2))
    count = 0
    for graph in range(1 << len(edges)):
        adj = [0] * n
        for i in bits(graph):
            a, b = edges[i]
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        search = clique_search(adj)
        for mask in range(1 << n):
            expected = max(
                subset.bit_count()
                for subset in range(1 << n)
                if not subset & ~mask
                and all(not (subset & ~(adj[v] | (1 << v))) for v in bits(subset))
            )
            assert search(mask, expected)
            assert not search(mask, expected + 1)
            count += 1
        search.cache_clear()
    print("Induced clique numbers", count)


def check_graph(n, r):
    adj, h, bound, join = build_graph(n, r)

    has_clique = clique_search(adj)

    def blocked(x, y):
        return has_clique(adj[x] & adj[y], r - 1)

    def check(final):
        assert not has_clique((1 << n) - 1, r + 1)
        assert len(set(adj)) == n
        for x, y in combinations(range(n), 2):
            if not (adj[x] >> y & 1) and (final or y >= h):
                assert blocked(x, y)
        deficit = turan(n, r) - sum(row.bit_count() for row in adj) // 2
        assert 0 <= deficit <= bound
        return deficit

    before = check(False)
    for x, y in combinations(range(h), 2):
        if not adj[x] >> y & 1 and not blocked(x, y):
            join(x, y)
            has_clique.cache_clear()
    after = check(True)
    print(f"r={r}, n={n}, outside={h}, deficits {before} then {after}")


if __name__ == "__main__":
    branch_inequalities()
    intersection_marks()
    residual_covers()
    cross_check_search()
    for case in [(64, 2), (96, 3), (132, 4), (171, 5), (252, 6)]:
        check_graph(*case)

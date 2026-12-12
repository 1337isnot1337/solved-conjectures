"""Finite consistency checks for the large-sample proof. Uses only Python 3."""
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial


def chunks(items, size):
    return [items[i:i + size] for i in range(0, len(items), size)]


def check_array(n, s, t):
    """Test size, unique cross-column coverage and full pair coverage."""
    a = t // s
    step = factorial(s)
    r = 1 + step
    while r * s * a < n:
        r += step
    assert r * s * a >= n and (r == 1 + step or (r - step) * s * a < n)
    cells = [[[] for _ in range(r)] for _ in range(s)]
    for x in range(n):
        cells[x % s][x // s % r].append(x)
    pairs = set()
    for c, d in product(range(r), repeat=2):
        req = [x for i in range(s) for x in cells[i][(c + d*i) % r]]
        assert len(req) <= t
        for e in combinations(sorted(req), 2):
            if e[0] % s != e[1] % s:
                assert e not in pairs
                pairs.add(e)
    assert len(pairs) == sum(x % s != y % s for x, y in combinations(range(n), 2))
    for col in cells:
        groups = chunks([x for cell in col for x in cell], t // 2)
        for a1, a2 in combinations_with_replacement(groups, 2):
            req = sorted(set(a1 + a2))
            assert len(req) <= t
            pairs.update(combinations(req, 2))
    assert len(pairs) == comb(n, 2)
    return r


def check_decrease():
    """Allow groups with several neighbors, both orientations and repetitions."""
    groups = [{0, 1}, {2}, {3, 4}, set()]
    v = set(range(5))
    possible = list(combinations(range(5), 2))

    def incidences(edges):
        return {(i, y) for e in edges for x, y in (e, e[::-1])
                for i, g in enumerate(groups) if x in g}

    tests = 0
    for mask in range(1 << len(possible)):
        edges = [e for j, e in enumerate(possible) if mask >> j & 1]
        before = incidences(edges)
        for sample in combinations(range(len(groups)), 2):
            union = set().union(*(groups[i] for i in sample))
            seen = {y for i, y in before if i in sample}
            for size in range(1, min(3, len(v - union)) + 1):
                for r in combinations(v - union, size):
                    response = set(r)
                    after = incidences(e for e in edges if response.intersection(e))
                    assert after <= before
                    assert len(before - after) >= len(seen - response)
                    tests += 1
    return tests


def check_sampling():
    """Check the multiple-hit estimate exactly, including repeated neighborhoods."""
    tests = 0
    for m in range(2, 15):
        for j in range(1, m + 1):
            for h in range(j, m + 1):
                # Double count (vertex, group sample) with the whole sample successful.
                actual = comb(h, j) * m**j
                bound = comb(m, j) * (h - j + 1)**j
                assert actual >= bound
                # The chance to miss is at most the with-replacement probability.
                assert comb(m - h, j) * m**j <= comb(m, j) * (m - h)**j
                tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to retain the assertions.")
    orders = []
    for s in (2, 3, 4):
        for t in (s, s + 1, 2*s, 3*s - 1):
            for n in (0, 1, 11, 50, 103, 181):
                orders.append(check_array(n, s, t))
    print("Arrays:", len(orders), "including composite orders", sorted(
        {r for r in orders if any(r % n == 0 for n in range(2, r))}))
    print("Sample and response tests:", check_decrease())
    print("Exact sampling inequalities:", check_sampling())

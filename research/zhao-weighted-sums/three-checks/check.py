"""Finite checks of the two different decoding hypotheses and estimates."""

from collections import Counter, defaultdict
from itertools import combinations, product


def representations(a):
    return Counter(x - y for x in a for y in a)


def test(t, p):
    k = len(t)
    assert k == len(set(t)) == len(set(p))
    indices = range(k)
    counts = defaultdict(set)
    params = defaultdict(set)
    for i, j, l in product(indices, repeat=3):
        w = p[i] + 2 * p[j] + 3 * p[l]
        counts[w].add(p[i] - p[j])
        params[w].add((t[i] - t[j], t[j] + t[l]))
    jp = max(map(len, counts.values()))
    jt = max(map(len, params.values()))
    s = max(Counter(a + 2 * b for a in p for b in p).values())
    assert min(jt, jp) >= s
    assert (jp * len(counts)) ** 3 * s ** 2 >= k ** 8
    assert (jt * len(counts)) ** 3 * s ** 2 >= k ** 7
    if s != 1:
        assert jp > 1 and jt > 1
        return None

    assert len({a - 2 * b for a in p for b in p}) == k * k
    # Product form of H(X-Y) >= 4 log(k)/3.
    r = representations(p)
    assert product_power(r) ** 3 <= k ** (2 * k * k)
    for d, n in r.items():
        group = {u + v for u in p for v in p if v + d in p}
        assert len(group) ** 2 >= n * k ** 2
    for d, n in representations(t).items():
        group = {p[i] + 2 * p[j] + 3 * z
                 for i, j in product(indices, repeat=2)
                 if t[i] - t[j] == d for z in p}
        assert len(group) ** 3 >= n * k ** 3
    return jt == 1, jp == 1


def product_power(r):
    result = 1
    for n in r.values():
        result *= n ** n
    return result


if __name__ == "__main__":
    stats = Counter()
    for k in range(2, 7):
        for rest in combinations(range(1, 18), k - 1):
            stats[test(range(k), (0,) + rest)] += 1
    print(sum(stats.values()), stats)
    # A single forced relation weighted 1,2,-3 across the three pairs.
    b = 32
    a = (0, 1, b, b + 1 + 3 * b ** 3, b ** 2, b ** 2 + 1 + 2 * b ** 3)
    assert test(range(6), a) == (True, False)
    # Four binary words relabelled to break the parameter condition.
    assert test((0, 1, 2, 4), (0, 1, 7, 8)) == (False, True)
    print("Both separations checked.")

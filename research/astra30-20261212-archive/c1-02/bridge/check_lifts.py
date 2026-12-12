"""Small exhaustive checks of the signed prefix construction in interval.md."""

from itertools import combinations_with_replacement, count


def pairs(a):
    return {x + y for x, y in combinations_with_replacement(a, 2)}


def sidon(a):
    return len(pairs(a)) == len(a) * (len(a) + 1) // 2


def test(e, r):
    powers = (pow(100 * (r + 1), i) for i in count(1))
    low, high = set(e), set()
    for d in range(-r, r + 1):
        if -d in e:
            continue
        p, q = next(powers), next(powers)
        low.update([p, q])
        high.add(d - p - q)
    for x in sorted(low - {0}):
        u = next(powers)
        low.add(u)
        high.add(-x - u)
    m = next(powers) + 1
    lifted = low | {m + v for v in high}
    assert {x for x in lifted if x <= r} == e
    assert max(lifted) < m and sidon(lifted)
    p = pairs(lifted - {0})
    assert p.isdisjoint(m - x for x in p)
    triples = {x + y for x in pairs(lifted) for y in lifted}
    assert all(m + d in triples for d in range(-r, r + 1) if d)
    exceptional = {sign*x for sign in (-1, 1) for x in low | high}
    assert all(m + d in triples for d in exceptional if d and d <= r)
    return len(lifted)


if __name__ == "__main__":
    positions = [-4, -3, -2, -1, 1, 2, 3, 4]
    sizes = []
    for mask in range(1 << len(positions)):
        prefix = {0} | {x for i, x in enumerate(positions) if mask & (1 << i)}
        if sidon(prefix):
            sizes.append(test(prefix, 5))
    print(len(sizes), "Sidon prefixes, lifted sizes", min(sizes), "to", max(sizes))


"""Small exact checks for Hegarty's essential-set asymptotic.

These check finite parts of the construction. They are not a proof of a limit.
"""

from itertools import combinations
from math import gcd, prod


def distances(n, steps):
    dist = [-1] * n
    dist[0] = 0
    queue = [0]
    for v in queue:
        for a in steps:
            w = (v + a) % n
            if dist[w] == -1:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist


def best(p, k):
    # p is prime, so every nonempty list here generates.
    return min((max(distances(p, a)), a)
               for a in combinations(range(1, p), k))


def overlapping_sets():
    # One occurrence of 1 helps reach farthest residues in both coordinates.
    n = 15
    steps = {1, 5, 12}
    for p, expected, target in [(3, {1, 5}, 1), (5, {1, 12}, 3)]:
        support = {x for x in steps if x % p}
        assert support == expected
        assert gcd(n, *(steps - support)) == p
        assert all(gcd(n, *(steps - support), x) == 1 for x in support)
        assert distances(p, steps)[target] == best(p, 2)[0]
    assert 13 % 3 == 1 and 13 % 5 == 3
    assert distances(n, steps)[13] == 2 < best(3, 2)[0] + best(5, 2)[0]
    print("Overlapping supports modulo 15, target 13: two terms versus three")


def verify_product(k, primes, t):
    coordinates = [best(p, k) for p in primes]
    for p, (d, _) in zip(primes, coordinates):
        if k == 2:
            assert (d + 2) ** 2 >= 3 * p
    if t:
        q = next(x for x in [13, 17, 19, 23, 29, 31]
                 if x > max(primes) and x - 1 > t * t)
        r = (q - 1 + t - 1) // t
        coordinates.append((t, tuple(range(1, r + 1))))
        primes = primes + (q,)
    n = prod(primes)
    steps = set()
    supports = []
    for p, (d, generators) in zip(primes, coordinates):
        unit = (n // p) * pow(n // p, -1, p)
        support = {a * unit % n for a in generators}
        assert len(support) == len(generators)
        assert steps.isdisjoint(support)
        steps.update(support)
        supports.append(support)
    actual = distances(n, steps)
    assert -1 not in actual
    parts = [distances(p, a) for p, (_, a) in zip(primes, coordinates)]
    for x, depth in enumerate(actual):
        assert depth == sum(row[x % p] for row, p in zip(parts, primes))
    assert max(actual) == sum(d for d, _ in coordinates)
    for support in supports[:len(primes) - int(t > 0)]:
        assert len(support) == k
        retained = steps - support
        assert -1 in distances(n, retained)
        for a in support:
            assert -1 not in distances(n, retained | {a})
    return n, max(actual) + 1


if __name__ == "__main__":
    overlapping_sets()
    for k, primes in [(2, (3, 5, 7)), (3, (5, 7, 11))]:
        data = [verify_product(k, primes, t) for t in range(6)]
        first = data[0][1]
        assert [h for _, h in data] == list(range(first, first + 6))
        print("k, joint residue counts and orders", k, data)

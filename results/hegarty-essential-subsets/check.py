"""Small exact checks for Hegarty's essential-set asymptotic.

These check finite parts of the construction. They are not a proof of a limit.
"""

from itertools import combinations, product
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


def check_plane():
    # Four directions for linear forms on the plane over F_3.
    plane = [(x, y) for x in range(3) for y in range(3) if x or y]
    directions = [(1, j) for j in range(3)] + [(0, 1)]
    tests = 0
    for mask in range(1, 1 << len(plane)):
        points = [v for i, v in enumerate(plane) if mask & (1 << i)]
        supports = {frozenset((x, y) for x, y in points if (x*a + y*b) % 3)
                    for a, b in directions}
        supports.discard(frozenset())
        for size in range(2, len(supports) + 1):
            for family in combinations(supports, size):
                if any(not any(e != f and e & f for f in family) for e in family):
                    continue
                # Two distinct directions span. Every pair of representatives
                # of distinct supports is independent.
                k = max(map(len, family))
                union = frozenset().union(*family)
                for e, f in combinations(family, 2):
                    assert e | f == union and len(union) <= 2*k - 1
                    tests += 1
    print("Same-prime overlapping families and basis choices", tests)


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


def binary_examples():
    def span(terms, start):
        seen = set(start)
        for a in terms:
            seen |= {x ^ a for x in seen}
        return seen

    def verify(n, columns, relations, t, k, supports):
        zero = span(relations, [0])
        reached = set(zero)
        assert all(a not in zero for a in columns)
        for _ in range(t):
            reached |= {x ^ a for x in reached for a in columns}
        assert len(reached) == 1 << n
        assert len(set(supports)) == len(supports)
        for support in supports:
            assert len(support) == k
            remaining = [a for i, a in enumerate(columns) if i not in support]
            subspace = span(remaining, zero)
            assert len(subspace) == 1 << (n - 1)
            for i in support:
                assert len(span([columns[i]], subspace)) == 1 << n
        print("Binary example, t, k, supports", t, k, len(supports))

    for t, d, extra in [(2, 2, 1), (3, 2, 0), (2, 3, 1)]:
        units = [1 << (d*i) for i in range(t)]
        columns = [u*v for u in units for v in range(1, 1 << d)]
        columns += [u ^ v for u, v in zip(units, units[1:])]
        columns += [1]*extra
        supports = [tuple(i for i, a in enumerate(columns) if (a & f).bit_count() % 2)
                    for f in range(1 << (t*d)) if all(f & u for u in units)]
        assert len(supports) == 1 << (t*(d-1))
        verify(t*d, columns, [], t, t*(1 << (d-1)) + extra, supports)

    for k, b in [(2, 2), (2, 5), (3, 3), (4, 2)]:
        columns = [1 << i for i in range(k*b)]
        mask = (1 << b) - 1
        relations = [mask ^ (mask << (b*i)) for i in range(1, k)]
        supports = list(product(*(range(i*b, (i+1)*b) for i in range(k))))
        assert len(supports) == b**k
        verify(k*b, columns, relations, (k*b+1)//2, k, supports)


if __name__ == "__main__":
    overlapping_sets()
    check_plane()
    binary_examples()
    for k, primes in [(2, (3, 5, 7)), (3, (5, 7, 11))]:
        data = [verify_product(k, primes, t) for t in range(6)]
        first = data[0][1]
        assert [h for _, h in data] == list(range(first, first + 6))
        print("k, joint residue counts and orders", k, data)

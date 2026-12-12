"""Finite checks for the Chae–Lee construction. No asymptotic inference."""

from itertools import combinations_with_replacement, product
from math import gcd


def group(p, dimension=1):
    size = p**dimension
    if dimension == 1:
        return tuple(tuple((x + y) % p for y in range(p)) for x in range(p))
    words = tuple(product(range(p), repeat=dimension))
    lookup = {word: i for i, word in enumerate(words)}
    return tuple(tuple(lookup[tuple((a+b) % p for a, b in zip(x, y))]
                       for y in words) for x in words)


def subsets(points):
    points = tuple(points)
    for mask in range(1 << len(points)):
        yield frozenset(x for i, x in enumerate(points) if (mask >> i) & 1)


def check_rules(p, dimension, k):
    """Try every B,P and nonempty T subject to the pure exclusions."""
    add = group(p, dimension)
    assert gcd(k, p) == 1
    whole = frozenset(range(len(add)))
    sets = tuple(subsets(whole))

    def plus(x, y):
        return frozenset(add[a][b] for a in x for b in y)

    def powers(x):
        values = [frozenset([0])]
        for _ in range(k):
            values.append(plus(values[-1], x))
        return values

    sums = {x: powers(x) for x in sets}
    trials = canceled = retained = removed = 0
    r = k - 1
    for b in sets:
        witnesses = []
        for i in range(1, r):
            for w in combinations_with_replacement(b, i):
                value = 0
                for x in w:
                    value = add[value][x]
                active = frozenset(x for x in w if w.count(x) % p)
                witnesses.append((i, value, active, set(w) - active))
        for palette in sets:
            pure = sums[b][k].union(*sums[palette][1:])
            if pure == whole:
                continue
            for holes in subsets(whole - pure):
                if not holes:
                    continue
                trials += 1
                lost = set()
                inactive = set()
                for i, value, active, silent in witnesses:
                    if plus([value], sums[palette][k-i]) & holes:
                        assert value and active
                        lost.update(active)
                        inactive.update(silent)
                kept = b - lost
                safe = frozenset(c for c in palette
                                 if not plus(sums[b][r], [c]) & holes)
                assert not sums[kept | safe][k] & holes
                assert not plus(sums[b][r], safe) & holes
                for i in range(1, r):
                    assert not plus(sums[kept][i], sums[palette][k-i]) & holes
                canceled += bool(inactive & kept)
                removed += bool(lost)
                retained += bool(kept and safe
                                 and plus(sums[kept][r], safe) == whole - holes)
    print((p, dimension, k), trials, removed, canceled, retained)
    return trials, removed, canceled, retained


def cyclic_threshold(n, k):
    """Enumerate input sets as bit masks, including all repeated summands."""
    full = (1 << n) - 1
    image = set()
    for a in range(full + 1):
        power = a
        for _ in range(1, k):
            nxt = 0
            x = a
            while x:
                bit = x & -x
                i = bit.bit_length() - 1
                nxt |= ((power << i) & full) | (power >> (n-i))
                x ^= bit
            power = nxt
            if power == full:
                break
        image.add(power)
    f = n - 1 - max(x.bit_count() for x in range(full + 1) if x not in image)
    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("(modulus, dimension, k) trials deletions inactive-survivals covers")
    profiles = [check_rules(*args) for args in
                [(5, 1, 3), (7, 1, 4), (6, 1, 5), (2, 3, 5), (3, 2, 4)]]
    assert all(sum(col) > 0 for col in zip(*profiles))
    thresholds = {5: [1, 0], 7: [0, 0, 1], 11: [2, 0, 0], 13: [1, 1, 0]}
    for n, expected in thresholds.items():
        values = [cyclic_threshold(n, k) for k in (3, 4, 5) if gcd(k, n) == 1]
        assert values == expected
        print(n, values)

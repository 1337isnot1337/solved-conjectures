"""Finite checks of the matching and separation steps in mixed-fields.md."""

from itertools import combinations, product
from math import comb


def cells():
    # h_2 = 2 and h_3 = 3. Check the entire label set, including the diagonal.
    labels = list(map(set, combinations(range(10), 5)))
    types = set()
    for a, b in product(labels, repeat=2):
        r = len(a & b)
        tests = (r % 2, comb(r, 2) % 3)
        assert tests == (int(r % 2 == 1), int(r % 3 == 2))
        assert (tests == (1, 1)) == (a == b)
        types.add(tests)
    assert len(types) == 4
    for p, h in ((2, 8), (3, 9)):
        for r in range(8 * 9):
            assert comb(r, h - 1) % p == (r % h == h - 1)
    return len(labels)


# Bits 0 and 1 are the coefficients of 1 and omega.
def mul(a, b):
    value = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return value ^ (7 if value & 4 else 0)


def interpolate():
    for a, b, c in product(range(4), repeat=3):
        def poly(x):
            return a ^ mul(x, b ^ mul(x, c))

        assert mul(3, poly(0)) ^ mul(2, poly(1)) ^ poly(2) == c
    for a, b in product(range(3), repeat=2):
        assert any((a + b*x + x*x) % 3 for x in range(3))


def admissible(points, add, test):
    # Bucket every edge passing this single test, before assigning overlapping
    # edges to other colors. Check the forbidden triangle directly.
    buckets = {}
    for x, y in combinations(points, 2):
        if test(x, y):
            buckets.setdefault(add(x, y), []).append((x, y))
    assert buckets
    for edges in buckets.values():
        support = set().union(*edges)
        assert len(support) == 2 * len(edges)
        for x, y in edges:
            assert not any(test(x, z) and test(y, z) for z in support - {x, y})
    return sum(map(len, buckets.values()))


def matchings():
    product_list4 = list(product(range(4), repeat=2))
    product_list3 = list(product(range(3), repeat=4))
    counts = []
    for scale in (3, 2, 1):
        def bit(x, y):
            value = mul(x[0], y[1]) ^ mul(x[1], y[0])
            return mul(scale, value) & 1

        counts.append(admissible(product_list4, lambda x, y: (x[0] ^ y[0], x[1] ^ y[1]), bit))
    for s in (1, 2):
        def norm(x, y):
            return 2 * sum((a-b)**2 for a, b in zip(x, y)) % 3 == s

        counts.append(admissible(product_list3, lambda x, y: tuple((a+b) % 3 for a, b in zip(x, y)), norm))
    return counts


def separates():
    # Translation lets us test only triples with first word zero.
    masks = []
    for v in list(product(range(3), repeat=5))[1:]:
        values = list(v)
        for a, b in combinations(v, 2):
            values.extend(((a+b) % 3, (a-b) % 3))
        assert len(values) == 25
        masks.append(tuple(sum(1 << i for i, x in enumerate(values) if x == t)
                           for t in (1, 2)))
    for (a, b), (c, d) in combinations(masks, 2):
        assert a & d or b & c
    assert 2 * 32 < 120 and 34 * 1000 < 143 * 240
    return comb(len(masks), 2)


if __name__ == "__main__":
    interpolate()
    print("cells", cells(), "matching edge counts", matchings(), "separation pairs", separates())

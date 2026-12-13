"""Check the inverse switching spaces directly from pair collisions in small fields."""

from itertools import combinations


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            index = row.bit_length() - 1
            if index not in pivots:
                pivots[index] = row
                break
            row ^= pivots[index]
    return len(pivots)


def check(n, modulus):
    q = 1 << n

    def mul(x, y):
        product = 0
        while y:
            if y & 1:
                product ^= x
            x <<= 1
            if x & q:
                x ^= modulus
            y >>= 1
        return product

    # Every nonzero residue is a unit, so this quotient is a field.
    inv = [0] + [next(y for y in range(1, q) if mul(x, y) == 1)
                 for x in range(1, q)]

    def trace(x):
        total = 0
        for _ in range(n):
            total ^= x
            x = mul(x, x)
        assert total in (0, 1)
        return total

    pairs = {(x ^ y, inv[x] ^ inv[y]): (1 << x) | (1 << y)
             for x, y in combinations(range(q), 2)}
    assert len(pairs) == q * (q - 1) // 2

    def column(fun):
        return sum(fun(x) << x for x in range(q))

    affine = [(1 << q) - 1] + [column(lambda x: (x >> j) & 1) for j in range(n)]
    tr = [trace(x) for x in range(q)]
    masks = [column(lambda x: tr[mul(b, inv[x])]) for b in range(q)]
    directions = range(1, q) if n <= 7 else [1]
    counts = set()
    for u in directions:
        # Compare each pair with the unique possible partner.
        planes = set()
        for (a, b), pair in pairs.items():
            partner = pairs.get((a, b ^ u))
            if partner is not None:
                planes.add(pair | partner)
        assert all(p.bit_count() == 4 for p in planes)
        generators = affine + [masks[b] for b in range(q) if tr[mul(b, u)] == 0]
        assert rank(generators) == 2 * n
        assert rank(planes) == q - 2 * n
        assert not any((p & g).bit_count() % 2 for p in planes for g in generators)
        counts.add(len(planes))
    assert len(counts) == 1
    print(f"n={n} directions={len(directions)} planes={counts.pop()} "
          f"rank={q - 2 * n} switch_dimension={2 * n}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for degree, polynomial in [(3, 0xB), (5, 0x25), (7, 0x83), (9, 0x211)]:
        check(degree, polynomial)

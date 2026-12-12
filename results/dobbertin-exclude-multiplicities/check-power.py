"""Direct checks of the APN power bound and its mixed Walsh identity."""

from collections import Counter
from itertools import combinations


def field(n, polynomial):
    q = 1 << n

    def mul(x, y):
        product = 0
        while y:
            if y & 1:
                product ^= x
            x <<= 1
            if x & q:
                x ^= polynomial
            y >>= 1
        return product

    # The powers of X run through every nonzero residue, so this is a field.
    powers = [1]
    for _ in range(q - 2):
        powers.append(mul(powers[-1], 2))
    assert sorted(powers) == list(range(1, q)) and mul(powers[-1], 2) == 1
    return q, mul, powers


def inspect(n, polynomial):
    q, mul, powers = field(n, polynomial)
    field_elements = range(q)
    seen = set()
    count = 0
    minimum = q
    for d in range(1, q):
        if d in seen:
            continue
        orbit = {d * (1 << i) % (q - 1) or q - 1 for i in range(n)}
        seen.update(orbit)
        f = [0] * q
        for i, x in enumerate(powers):
            f[x] = powers[i * d % (q - 1)]
        pairs = {(x ^ y, f[x] ^ f[y]) for x, y in combinations(field_elements, 2)}
        if len(pairs) != q * (q - 1) // 2:
            continue
        count += len(orbit)
        # Three choices of the first input per unordered triple.
        for a in (0, 1):
            for b in field_elements:
                if b == f[a]:
                    continue
                incidences = sum((x ^ a, f[x] ^ b) in pairs for x in field_elements)
                assert incidences % 3 == 0 and incidences > 0
                minimum = min(minimum, incidences // 3)
                if a == 1:
                    assert 44 * (2 * incidences + 2) >= 3 * q
        if n <= 5:
            check_identity(q, mul, f)
    assert len(seen) == q - 1
    print(f"n={n} APN exponents={count} minimum={minimum}")


def check_identity(q, mul, f):
    # Index all additive characters by the coordinate dot product.
    def sign(y):
        return 1 - 2 * (y.bit_count() & 1)

    def walsh(t, a, b):
        return sum(sign((x & a) ^ (mul(t, y) & b)) for x, y in enumerate(f))

    counts = Counter(f[x] ^ f[y] ^ f[1 ^ x ^ y] for x in range(q) for y in range(q))
    for t in range(2, q):
        squares = 0
        for a in range(q):
            for b in range(1, q):
                x, y, z = (walsh(c, a, b) for c in (1, t, mul(t, t)))
                squares += 4 * (2 * (x*x - q) + x*y + x*z)**2
                squares += (-2 * (x*x - q) + 3 * (y*y - q) + 2 * y*z)**2
        assert squares == q**2 * (q - 1) * (44 * (counts[t] + 2) - 3 * q)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for degree, modulus in [(3, 0xB), (4, 0x13), (5, 0x25), (6, 0x43),
                            (7, 0x83), (8, 0x11D), (9, 0x211)]:
        inspect(degree, modulus)

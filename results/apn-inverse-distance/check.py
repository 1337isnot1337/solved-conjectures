"""Finite certificates for the inverse APN distance theorem. Run with Python 3.12."""
from itertools import combinations


def check(n, modulus, maximum, ell, zero, smallest, certificate):
    q = 1 << n

    def mul(x, y):
        value = 0
        while y:
            if y & 1:
                value ^= x
            x <<= 1
            if x & q:
                x ^= modulus
            y >>= 1
        return value

    # In the indicated quotient of F_2[X] every nonzero element has an inverse.
    inv = [0] + [next(y for y in range(1, q) if mul(x, y) == 1)
                 for x in range(1, q)]

    def sign(x):
        trace = 0
        for _ in range(n):
            trace ^= x
            x = mul(x, x)
        assert trace in (0, 1)
        return 1 - 2 * trace

    signs = [sign(x) for x in range(q)]
    sums = [sum(signs[mul(v, x) ^ inv[x]] for x in range(1, q))
            for v in range(1, q)]
    assert max(map(abs, sums)) == maximum
    assert (q - maximum) // 6 == ell  # ceil((q - 5 - maximum)/6)

    # A pair sum identifies at most one unordered pair.
    pairs = {}
    for a, b in combinations(range(q), 2):
        key = (a ^ b, inv[a] ^ inv[b])
        assert key not in pairs
        pairs[key] = (a, b)

    def row(x, g):
        assert g != inv[x]
        triples = []
        for z in range(q):
            key = (x ^ z, g ^ inv[z])
            if key in pairs:
                a, b = pairs[key]
                if z < a:
                    triples.append((z, a, b))
        support = {v for block in triples for v in block}
        assert x not in support and len(support) == 3 * len(triples)
        return triples, support

    assert len(row(0, 1)[0]) == zero > ell
    rows = {g: row(1, g) for g in range(q) if g != 1}
    assert min(len(t) for t, _ in rows.values()) == smallest >= ell
    allowed = {g for g, (triples, _) in rows.items() if len(triples) == ell}
    print(n, maximum, ell, zero, smallest, sorted(allowed))
    if certificate is None:
        assert not allowed
        return

    g, first, pair, last = certificate
    orbit = set()
    value = g
    for _ in range(n):
        orbit.add(value)
        value = mul(value, value)
    assert orbit == allowed
    assert first in rows[g][0] and last in rows[g][0]
    candidates = [(z, h) for z in first if z for h in allowed
                  if inv[z] in rows[h][1]]
    assert candidates == [pair]
    z, h = pair
    possible = {z} | {mul(z, u) for u in rows[h][1]}
    assert possible.isdisjoint(last)
    print("Forced (z, zG(z)):", pair, "misses", last)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check(3, 0xB, 5, 0, 1, 1, None)
    check(5, 0x25, 11, 3, 5, 3, (3, (11, 18, 24), (24, 17), (3, 21, 23)))
    check(7, 0x83, 21, 17, 21, 18, None)
    check(9, 0x211, 45, 77, 85, 77, (28, (98, 402, 497), (98, 336), (12, 194, 207)))

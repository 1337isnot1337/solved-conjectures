"""Exact checks of the scalar estimates and the subspace count. Python 3.12."""
from collections import Counter
from itertools import combinations


def table(k, modulus):
    q = 1 << k

    def multiply(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            a <<= 1
            if a & q:
                a ^= modulus
            b >>= 1
        return c

    m = [[multiply(a, b) for b in range(q)] for a in range(q)]
    assert all(len(set(row)) == q for row in m[1:])
    return m


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def check_bias(k, modulus):
    m = table(k, modulus)
    q = 1 << k
    # Each nonempty proper set of coordinates gives one ANF monomial.
    monomials = [sum(1 << a for a in range(q) if a & s == s)
                 for s in range(1, q - 1)]
    for mask in range(1, 1 << len(monomials)):
        bits = 0
        d = 0
        for s, values in enumerate(monomials, 1):
            if mask >> (s - 1) & 1:
                bits ^= values
                d = max(d, s.bit_count())
        h = binary_rank(sum(((bits >> x) & 1) << j for j, x in enumerate(row))
                        for row in m[1:])
        assert q - bits.bit_count() >= 1 << (k - d)
        bias = abs(q - 2 * bits.bit_count())
        if d == 1:
            assert bias == 0
        else:
            den = d * (d - 1) * h
            r = (k * k + den - 1) // den
            power = 1 << (d - 1)
            assert (bias ** power << r) <= (d - 1) * q ** power
    print("Scalar truth tables:", k, (1 << len(monomials)) - 1)


def counts(f):
    return Counter(f[x] ^ f[y] ^ f[x ^ y] for x, y in combinations(range(1, len(f)), 2)
                   if y < x ^ y)


def check_planes(k, modulus):
    m = table(k, modulus)
    q = 1 << k
    cub = [m[x][m[x][x]] for x in range(q)]

    def g(x, y):
        return cub[x] ^ (m[x][m[y][y]] if k % 2 else 0) ^ m[c][cub[y]]

    for c in range(q):
        if all(g(x, 1) for x in range(q)):
            break
    assert c and all(g(x, 1) for x in range(q))
    f = [(m[x][y] << k) | g(x, y) for x in range(q) for y in range(q)]
    mu = counts(f)
    assert not mu[0] and len(mu) == q * q - 1
    total = (q * q - 1) // 3
    assert sum(mu.values()) == total * (q * q // 2 - 1)
    restricted = Counter()
    for a, b in [(a, 1) for a in range(q)] + [(1, 0)]:
        values = [f[(m[x][a] << k) | m[x][b]] for x in range(q)]
        sub = counts(values)
        assert not sub[0] and all(t < q for t in sub)
        for t in range(1, q):
            if k % 2:
                assert sub[t] == (q - 2) // 6
            else:
                assert sub[t] >= (1 << (k // 2 - 1)) - 1
        restricted.update(sub)
    assert all(mu[t] == restricted[t] for t in range(1, q))
    for t, value in mu.items():
        x, y = divmod(t, q)
        orbit = {(m[m[a][a]][x] << k) | m[cub[a]][y] for a in range(1, q)}
        assert all(mu[u] == value for u in orbit)
        h = binary_rank(orbit)
        r = (k * k + 2 * h - 1) // (2 * h)
        assert value * (q - 1) >= total * (q // 4 - 1)
        loss = total * (q - 2) - 2 * (q - 1) * value
        assert (max(0, loss) ** 2 << r) <= (total * q) ** 2
    print("Plane counts (k, c, all minimum, vertical minimum):",
          k, c, min(mu.values()), min(restricted.values()))


if __name__ == "__main__":
    for k, mod in [(3, 0xB), (4, 0x13), (5, 0x25), (6, 0x43)]:
        if k <= 4:
            check_bias(k, mod)
        check_planes(k, mod)

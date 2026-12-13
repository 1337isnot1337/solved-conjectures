"""Check small failure sets in the quadratic lemma and the spectral double count."""

from collections import Counter
from itertools import combinations, product


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            if v.bit_length() not in pivots:
                pivots[v.bit_length()] = v
                break
            v ^= pivots[v.bit_length()]
    return len(pivots)


def quadratic_test(d=5):
    # Unknowns are d coordinate lists of the nonconstant square-free monomials.
    q = 1 << d
    monomials = [i for i in range(1, q) if i.bit_count() <= 2]
    size = len(monomials)
    constraints = {}
    for z in range(1, q):
        row = sum(1 << i for i, m in enumerate(monomials) if m & z == m)
        pivot = row << (size * (z.bit_length() - 1))
        constraints[z] = [(row << (size * j)) ^ (pivot if z >> j & 1 else 0)
                          for j in range(d) if j != z.bit_length() - 1]

    # Enumerate every affine codimension-two correction, also checking that
    # its failure set of size q/4-1 determines it uniquely.
    corrections = set()
    for b, c in combinations(range(1, q), 2):
        for s, t in ((1, 0), (0, 1), (1, 1)):
            flat = frozenset(z for z in range(q)
                             if (z & b).bit_count() % 2 == s and (z & c).bit_count() % 2 == t)
            for p in flat:
                corrections.add((flat - {p}, p))
    allowed = {a for a, p in corrections}
    assert len(allowed) == len(corrections) == 3720

    # Every set of fewer than eight nonzero points has a maximal independent
    # subset that can be carried to initial unit vectors by a change of basis.
    # Conjugate the quadratic by the same map. Duplicates in this list are fine.
    count = Counter()
    for k in range(d + 1):
        basis = {1 << i for i in range(k)}
        other = sorted(set(range(1, 1 << k)) - basis)
        for j in range(q // 4 - k):
            for extra in combinations(other, j):
                bad = frozenset(basis.union(extra))
                rows = (v for z in constraints if z not in bad for v in constraints[z])
                dimension = size * d - rank(rows)
                # Affine scalar multiples of the input span d+1 dimensions.
                # A correction adds an independent vector precisely when its
                # entire failure set is allowed.
                assert dimension == d + 1 + int(bad in allowed), (bad, dimension)
                count[dimension] += 1
    print("dimension-five support tests by kernel dimension", sorted(count.items()))
    print("distinct minimum correction supports", len(allowed))


def multiply(a, b):
    # GF(16), modulus X^4 + X + 1.
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0x13
    return result


def power(x, k):
    z = 1
    for _ in range(k):
        z = multiply(z, x)
    return z


def spectral_test(name, f):
    q = len(f)
    points = range(q)
    pairs = list(product(points, repeat=2))
    polar = [[f[x ^ y] ^ f[x] ^ f[y] for y in points] for x in points]
    assert all(row.count(0) == 2 for row in polar[1:])
    u = [polar[x].index(f[x]) for x in points]
    fails = {(x, y) for x, y in pairs
             if polar[x][u[y]] ^ polar[y][u[x]] not in {0, polar[x][y]}}
    signs = [[(b & z).bit_count() % 2 for z in points] for b in points]
    witnesses = Counter()
    mass = zeros = 0
    for a, b, c in product(signs, repeat=3):
        h = [a[f[x]] ^ b[f[y]] ^ c[polar[x][y]] for x, y in pairs]
        if 2 * sum(h) != q * q:
            continue
        zeros += 1
        radical = [i for i in range(q * q)
                   if all(h[i ^ (1 << k)] == h[i] ^ h[1 << k] for k in range(8))]
        mass += len(radical)
        witnesses.update(pairs[i] for i in radical if h[i])
    assert set(witnesses) == fails and all(v == q for v in witnesses.values())
    assert mass == 2 * q * len(fails)
    assert bool(mass) == (name != "cube")
    print(name, "zeros", zeros, "radical mass", mass, "failures", len(fails))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    quadratic_test()
    cube = [power(x, 3) for x in range(16)]
    spectral_test("cube", cube)
    # The controls satisfy F(x) in B(x,V) but violate the normalization of
    # the zero fibre. They test the identity, not the stability assertion.
    spectral_test("translated", [cube[x ^ 1] ^ 1 for x in range(16)])
    spectral_test("linear perturbation", [cube[x] ^ power(x, 8) for x in range(16)])

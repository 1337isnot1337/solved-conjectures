"""Small deterministic checks for the shift-set arguments (standard library)."""

from collections import Counter
from itertools import product


def field(q, poly):
    def mult(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & q:
                x ^= poly
            y >>= 1
        return z

    m = [[mult(x, y) for y in range(q)] for x in range(q)]
    assert all(set(row) == set(range(q)) for row in m[1:])
    return m


def blocks(m, R, W, S):
    """Enumerate the samples before intersecting with any point set."""
    q = len(m)
    assert 2 * len(R) * (len(S) - 1) <= q - 1
    assert all(m[w][v] in S for w, v in product(W, repeat=2))
    assert all(u ^ v in S for u, v in product(S, repeat=2))
    counts = Counter()
    num = 0
    for z, a in product(range(1, q), range(q)):
        zz = m[z][z]
        if any(m[a][a] ^ m[zz][s] in R for s in S):
            continue
        for b in range(q):
            B = [(a ^ m[z][w], b ^ m[m[a][z]][w] ^ m[zz][s]) for w, s in product(W, S)]
            assert len(set(B)) == len(B)
            for x, u in B:
                for y, v in B:
                    assert u ^ v ^ m[x][y] not in R
            counts.update(B)
            num += 1
    for x, u in product(range(q), repeat=2):
        if m[x][x] in R:
            assert counts[x, u] == 0
        else:
            assert 2 * counts[x, u] >= (q - 1) * len(W) * len(S)
    return num


def collinear(m, R):
    """Return a bad direction and intercept if the sufficient test fails."""
    U = {(b ^ a, c ^ a) for a, b, c in product(R, repeat=3)}
    for d in range(2, len(m)):
        counts = Counter(t ^ m[d][s] for s, t in U)
        for intercept, n in counts.items():
            if n >= 3:
                return d, intercept
    return None


def check_lift(m, R):
    q = len(m)
    assert len(R) == 4 and all(r % 4 == i for i, r in enumerate(R))
    assert collinear(m, R) is None
    # The kernel consists of the elements with two low bits zero.
    neighborhoods = []
    for x, u in product(range(q), range(0, q, 4)):
        row = 0
        for y in range(q):
            xy = m[x][y]
            v = u ^ xy ^ R[xy % 4]
            assert not v % 4
            if (x, u) != (y, v):
                row |= 1 << ((y * q + v) // 4)
        neighborhoods.append(row)

    # For fixed i, repeated pairs among neighborhoods of its neighbors
    # might need a third witness. Track the first two sightings by bit masks.
    n = len(neighborhoods)
    seen = 0
    for i, row in enumerate(neighborhoods):
        once = [0] * n
        twice = [0] * n
        while row:
            bit = row & -row
            row ^= bit
            others = neighborhoods[bit.bit_length() - 1]
            assert others & (1 << i)
            others = (others >> (i + 1)) << (i + 1)
            while others:
                bit = others & -others
                others ^= bit
                j = bit.bit_length() - 1
                assert not twice[j] & others
                twice[j] |= once[j] & others
                once[j] |= others
        seen += sum(row.bit_count() for row in once)
    return n, seen


if __name__ == "__main__":
    m = field(16, 19)
    print("blocks", blocks(m, {1, 6}, {0, 2}, {0, 2, 4, 6}))
    print("blocks", blocks(m, {1}, set(range(4)), set(range(8))))
    print("points and triples", check_lift(field(64, 67), (0, 1, 2, 19)))

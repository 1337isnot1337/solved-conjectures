"""Small exact identity checks for the pair-codegree FEI proof, standard Python."""

from itertools import combinations, product


def check(ok):
    if not ok:
        raise ArithmeticError("identity failed")


def chi(t, x):
    return (-1) ** (t & x).bit_count()


def transform(values):
    return [sum(a * chi(x, t) for x, a in enumerate(values))
            for t in range(len(values))]


def test_parseval():
    # Coordinate 0 is the restriction bit. Test all three-bit signs.
    for f in product((-1, 1), repeat=8):
        spec = transform(f)
        left, right = transform(f[::2]), transform(f[1::2])
        for j, (a, b) in enumerate(zip(left, right)):
            check(spec[2*j] ** 2 + spec[2*j+1] ** 2 == 2*(a*a + b*b))
        check(sum(t*t for t in spec[1::2]) ==
              16 * sum(a != b for a, b in zip(f[::2], f[1::2])))


def test_cliques():
    # Representative graph with a triangle, two extra edges and an isolate.
    graph = {(0, 1), (1, 2), (0, 2), (2, 3), (3, 4)}
    for active in range(64):
        vertices = [i for i in range(6) if active >> i & 1]
        bad = sum(e not in graph for e in combinations(vertices, 2))
        value = sum((-2)**(k-1) for k in range(1, len(vertices)+1)
                    for c in combinations(vertices, k)
                    if all(e in graph for e in combinations(c, 2)))
        error = value - len(vertices) % 2
        if not bad:
            check(error == 0)
        check(error**2 <= (1+len(vertices)*3**3)**2 * bad)


def test_projection():
    # Two anchors with forced extra bits, one shared outside bit.
    # Use every low-frequency cutoff, including nontrivial small projections.
    a, b, u, v, extra = 3, 12, 19, 44, 64
    inputs = range(128)
    terms = [1, 5, 6, 11, 26, 39, 67, 73, 124]
    g = [(-1)**sum((x & e) == e for e in terms) for x in inputs]

    def block(j, union, cutoff):
        frequencies = [s for s in range(16)
                       if (s & ~j) == 0 and s.bit_count() < cutoff]
        kernel = [sum(chi(s, j ^ x) for s in frequencies) for x in inputs]
        values = [g[x] * ((x & union) == union) for x in inputs]
        predicted = [kernel[x] * g[x | j] * (((x | j) & union) == union)
                     for x in inputs]  # four times the projection
        for t, (actual, expected) in enumerate(zip(transform(values),
                                                    transform(predicted))):
            check(expected == (4*actual if (t & j) in frequencies else 0))
        return kernel, predicted

    for s, t in product(range(1, 4), repeat=2):
        ka, wa = block(a, u, s)
        kb, wb = block(b, v, t)
        rhs = 0
        for z in [0, extra]:
            forced = z | (u ^ a) | (v ^ b)
            ma = sum(ka[x] * g[x | b | forced] for x in range(4))
            mb = sum(kb[y] * g[y | a | forced] for y in range(0, 16, 4))
            rhs += ma * mb
        check(sum(x*y for x, y in zip(wa, wb)) == rhs)


def test_overlap():
    # The kernel sees the common input bits. The opposite sign sees ones.
    # Compare the factored sum to the raw inner product for both possibilities.
    inputs = range(128)
    terms = [1, 5, 6, 11, 26, 39, 67, 73, 124]
    g = [(-1)**sum((x & e) == e for e in terms) for x in inputs]

    def subsets(a):
        return [x for x in inputs if x & a == x]

    def kernel(j, limit):
        freqs = [s for s in subsets(j) if s.bit_count() < limit]
        return [sum(chi(s, j ^ x) for s in freqs) for x in inputs]

    for a, b, u, v in [(7, 14, 23, 46), (7, 28, 39, 30), (7, 25, 15, 57)]:
        extras = (u ^ a) | (v ^ b)
        for s, t in product(range(1, 5), repeat=2):
            ka, kb = kernel(a, s), kernel(b, t)
            actual = sum(ka[x] * g[x | a] * kb[x] * g[x | b] for x in inputs
                         if x & extras == extras)
            expected = 0
            for z in subsets(127 ^ (u | v)):
                for w in subsets((u & v) & ~extras):
                    ma = sum(ka[x | w | extras] * g[x | v | extras | z]
                             for x in subsets(a & ~v))
                    mb = sum(kb[y | w | extras] * g[y | u | extras | z]
                             for y in subsets(b & ~u))
                    expected += ma * mb
            check(actual == expected)


if __name__ == "__main__":
    test_parseval()
    test_cliques()
    test_projection()
    test_overlap()
    print("Passed 256 sign tables, 64 activation patterns, 9 disjoint and 48 overlapping projection pairs.")

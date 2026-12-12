"""Finite consistency checks for two steps in the Schütte rank argument."""

from itertools import combinations_with_replacement, product


def spaces(dim):
    subs = {frozenset({0})}
    for v in range(1, 1 << dim):
        subs |= {s.union(x ^ v for x in s) for s in subs}
    return subs


def orthogonal(matrix, x, sub):
    return all(not matrix[x][y] for y in sub)


def test_quotient(matrix, parts, subspaces):
    sub = {0}
    for piece in subspaces:
        sub = {x ^ y for x in sub for y in piece}
    radical = {x for x in sub if orthogonal(matrix, x, sub)}
    eligible = {}
    for team, part in enumerate(parts):
        for x in part:
            h = subspaces[team]
            reps = {x ^ v for v in h if orthogonal(matrix, x ^ v, sub)}
            assert bool(reps) == orthogonal(matrix, x, radical)
            if reps:
                eligible[team, x] = reps
            else:
                other = 1 - team if len(parts) == 2 else 0
                assert any(matrix[x][v] for v in radical & subspaces[other])
    cases = 0
    for (i, x), (j, y) in product(eligible, repeat=2):
        if len(parts) == 2 and i == j:
            continue
        virtual = {matrix[u][v] for u in eligible[i, x] for v in eligible[j, y]}
        assert len(virtual) == 1
        for v in eligible[j, y]:
            if not matrix[x][y ^ v]:
                assert matrix[x][y] in virtual
                cases += 1
    return len(radical) > 1, cases


def forms():
    pairs = list(combinations_with_replacement(range(3), 2))
    for mask in range(1 << len(pairs)):
        rows = [0, 0, 0]
        for p, (i, j) in enumerate(pairs):
            if (mask >> p) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        pts = range(8)
        images = [0]
        for row in rows:
            images += [x ^ row for x in images]
        m = [[(u & y).bit_count() % 2 for y in pts] for u in images]
        for sub in spaces(3):
            yield m, [pts], [sub]
    m = [[((x >> 2 & y) ^ (y >> 2 & x)).bit_count() % 2 for y in range(16)]
         for x in range(16)]
    for a, b in product(spaces(2), repeat=2):
        yield m, [range(4), range(0, 16, 4)], [a, {v << 2 for v in b}]


def tuple_test():
    # Take two requested vectors and three differences, columns 10, 01, 11.
    # Compare the Fourier expression with direct enumeration for every set.
    first = second = 0
    for mask in range(1, 256):
        pts = [x for x in range(8) if mask >> x & 1]
        counts = [0] * 8
        for x, y in product(pts, repeat=2):
            counts[x ^ y] += 1
        freq = [sum((-1) ** (x & i).bit_count() for x in pts) ** 2 for i in range(8)]
        coefficients = [freq[i] * freq[j] * freq[i ^ j] for i, j in product(range(8), repeat=2)]
        test = sum(coefficients) < 2 * len(pts) ** 6
        first += test
        for u, v in product(range(8), repeat=2):
            direct = sum(counts[u ^ z] * counts[v ^ z] * counts[z] for z in range(8))
            inverse = sum(w * (-1) ** ((u & (ij >> 3)).bit_count() + (v & ij).bit_count())
                          for ij, w in enumerate(coefficients))
            assert inverse == direct * 64
            assert not test or direct > 0
            second += 1
    return first, second


if __name__ == "__main__":
    checks = [test_quotient(*data) for data in forms()]
    print("Restrictions, nontrivial radicals, corrected evaluations:",
          len(checks), *(sum(row) for row in zip(*checks)))
    print("Strict Fourier tests, exact tuple counts:", *tuple_test())

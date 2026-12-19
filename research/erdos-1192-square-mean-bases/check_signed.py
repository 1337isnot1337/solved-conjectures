"""Finite checks for SIGNED.md. Standard library only, Python 3.11 or later."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb


def prime_case(p, lower, order):
    """Compare signed product sets with rational reconstruction in F_p[T]/F."""
    # F is monic with the supplied lower coefficients, constant first.
    n = len(lower)
    r = n - 1
    one = (1,) + (0,) * r

    def scale(v):
        c = next(a for a in reversed(v) if a)
        return tuple(a * pow(c, -1, p) % p for a in v)

    def shift(v):
        return tuple((a - v[-1] * b) % p for a, b in zip((0,) + v, lower))

    def multiply(v, w):
        out = [0] * n
        for c in w:
            out = [(a + c * b) % p for a, b in zip(out, v)]
            v = shift(v)
        return tuple(out)

    def power(v, e):
        out = one
        while e:
            if e % 2:
                out = multiply(out, v)
            e //= 2
            v = multiply(v, v)
        return scale(out)

    def monic_classes():
        for j in range(n):
            for prefix in product(range(p), repeat=j):
                yield prefix + (1,) + (0,) * (r - j)

    def affine_root(a):
        return (pow(a, n, p) + sum(c * a**i for i, c in enumerate(lower))) % p == 0

    linear = [one] + [((-a) % p, 1) + (0,) * (r - 1)
                      for a in range(p) if not affine_root(a)]
    split = [{one}]
    for d in range(1, r + 1):
        terms = {multiply(v, w) for v in split[-1] for w in linear}
        assert len(terms) == comb(len(linear) + d - 1, d)
        split.append(terms)

    direct = []
    for d in range(r + 1):
        inv = [power(w, order - 1) for w in split[r - d]]
        direct.append({scale(multiply(v, w)) for v in split[d] for w in inv})

    def kernel(rows, cols):
        # Row-reduce, returning nullity and one nonzero vector if possible.
        mat = [list(row) for row in rows]
        pivots = []
        for j in range(cols):
            k = len(pivots)
            i = next((i for i in range(k, len(mat)) if mat[i][j]), None)
            if i is None:
                continue
            mat[i], mat[k] = mat[k], mat[i]
            c = pow(mat[k][j], -1, p)
            mat[k] = [c * x % p for x in mat[k]]
            for i, row in enumerate(mat):
                if i != k:
                    mat[i] = [(x - row[j] * y) % p for x, y in zip(row, mat[k])]
            pivots.append(j)
        if len(pivots) == cols:
            return 0, None
        t = next(i for i in range(cols) if i not in pivots)
        v = [int(i == t) for i in range(cols)]
        for row, j in zip(mat, pivots):
            v[j] = -row[t] % p
        return cols - len(pivots), tuple(v)

    units = tests = bad_rank = missed = 0
    for w in monic_classes():
        columns = [w]
        while len(columns) < n:
            columns.append(shift(columns[-1]))
        if kernel(zip(*columns), n)[0]:
            continue
        units += 1
        missed += not any(w in s for s in direct)
        for d in range(r + 1):
            e = r - d
            # High coefficients of W Q must vanish, then P = W Q.
            rows = [row[:e + 1] for row in list(zip(*columns))[d + 1:]]
            dim, v = kernel(rows, e + 1)
            if dim != 1:
                bad_rank += 1
                continue
            q = scale(v + (0,) * d)
            a = scale(multiply(w, q))
            assert (a in split[d] and q in split[e]) == (w in direct[d])
            tests += 1
    assert units == order and tests + bad_rank == units * (r + 1)
    print(f"p={p} F={lower} units={units} full-rank={tests} "
          f"lower-rank={bad_rank} missed={missed}")


def binary_case(bits, modulus):
    """Four split nodes in characteristic two, with coincident branch equations."""
    q = 1 << bits
    mask = q - 1
    exp = [1]
    for _ in range(q - 2):
        x = 2 * exp[-1]
        exp.append(x ^ modulus if x >= q else x)
    assert sorted(exp) == list(range(1, q))
    log = {x: i for i, x in enumerate(exp)}
    nodes = (0, 1, 2, 3)
    # Addition in this polynomial basis is bitwise XOR. Opposite differences
    # agree, so complementary coefficients of D in (2) agree.
    coeff = {}
    for i, j in combinations_with_replacement(range(4), 2):
        if i == j:
            continue
        k, l = sorted(set(range(4)) - {i, j})
        u, v = nodes[i] ^ nodes[j], nodes[k] ^ nodes[l]
        assert u == v
        coeff[i, j] = (log[u] + 2 * log[v]) % mask
    b = [(0, 0, 0)]
    for t in range(q):
        if t not in nodes:
            b.append(tuple((log[t ^ a] - log[t]) % mask for a in nodes[1:]))

    def add(v, w, sign=1):
        return tuple((x + sign * y) % mask for x, y in zip(v, w))

    pair = {add(x, y) for x, y in combinations_with_replacement(b, 2)}
    plus = {add(x, y) for x in pair for y in b}
    mixed = {add(x, y, -1) for x in pair for y in b}
    assert len(plus) == comb(len(b) + 2, 3)

    def branch(t):
        v = (0,) + t
        out = 0
        for (i, j), c in coeff.items():
            out ^= exp[(c + v[i] + v[j]) % mask]
        return out == 0

    joint = Counter()
    missed = branch_count = 0
    for y in product(range(mask), repeat=3):
        z = tuple(-a % mask for a in y)
        assert branch(y) == branch(z)
        branch_count += branch(y)
        joint[y in mixed, z in mixed] += 1
        missed += all(t not in plus and t not in mixed for t in (y, z))
    assert len(joint) == 4
    print(f"q={q} mixed={sorted(joint.values())} common-branch={branch_count} "
          f"missed={missed}/{mask**3}")


if __name__ == "__main__":
    # Irreducible quartic, irreducible times linear, four split roots,
    # then irreducibles in the next two degrees.
    prime_case(2, (1, 0, 0, 1), 15)
    prime_case(5, (1, 0, 1, 1), 156)
    prime_case(7, (0, 1, 0, 1), 7**3 - 1)
    prime_case(7, (0, 1, 4, 1), 6**3)
    prime_case(5, (1, 0, 0, 0, 4), 781)
    prime_case(3, (1, 0, 0, 0, 1, 1), 364)
    # Additive moment curve, small characteristic, and two double roots.
    prime_case(7, (0, 0, 0, 0), 7**3)
    prime_case(3, (0, 0, 0, 0, 0), 3**4)
    prime_case(5, (0, 0, 1, 3), 4 * 5**2)
    binary_case(3, 0b1011)
    binary_case(4, 0b10011)
    binary_case(5, 0b100101)

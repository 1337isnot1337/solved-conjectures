"""Check the type F4 projection and tensor contractions exactly over F_2.

Run with Python 3.10+ and assertions enabled. Integer bit i denotes the
coefficient of basis vector i in a column. Matrices are lists of columns.
The proof in short-kernel.md explains the representation-theoretic steps.
"""

from collections import defaultdict
from itertools import combinations


def bits(v):
    while v:
        low = v & -v
        yield low.bit_length() - 1
        v ^= low


def xor(vectors):
    value = 0
    for v in vectors:
        value ^= v
    return value


def apply(matrix, v):
    return xor(matrix[i] for i in bits(v))


def independent(vectors):
    echelon = {}
    for v in vectors:
        r = v
        while r:
            j = r.bit_length() - 1
            if j not in echelon:
                echelon[j] = r
                yield v
                break
            r ^= echelon[j]


def rank(vectors):
    return sum(1 for _ in independent(vectors))


def add(w, u):
    return tuple(x + y for x, y in zip(w, u))


def weight(i):
    # The vector basis has order e1, f1, e2, f2, ...
    return tuple((-1) ** (i % 2) if i // 2 == j else 0 for j in range(4))


zero = (0, 0, 0, 0)
theta = (1, 1, 0, 0)
xi = (2, 1, 1, 0)
roots = [(i, j) for i, j in combinations(range(8), 2) if i ^ j != 1]
basis = [[r] for r in roots] + [[(0, 1), (2, 3)], [(2, 3), (4, 5)]]
awt = [add(weight(i), weight(j)) for i, j in roots] + [zero, zero]
dual = [roots.index(tuple(sorted((i ^ 1, j ^ 1)))) for i, j in roots] + [25, 24]


def bivector(i, j):
    if i == j:
        return 0
    if i ^ j == 1:
        # Only sums of an even number of diagonal terms are used.
        h1, h2 = 1 << 24, 1 << 25
        return [h1, 0, h2, h1 ^ h2][i // 2]
    return 1 << roots.index(tuple(sorted((i, j))))


def bracket(i, j):
    value = 0
    for x, y in basis[i]:
        for z, w in basis[j]:
            if x ^ z == 1:
                value ^= bivector(y, w)
            if x ^ w == 1:
                value ^= bivector(y, z)
            if y ^ z == 1:
                value ^= bivector(x, w)
            if y ^ w == 1:
                value ^= bivector(x, z)
    return value


ad = [[bracket(i, j) for j in range(26)] for i in range(26)]
pairs = list(combinations(range(26), 2))
index = {p: i for i, p in enumerate(pairs)}
wedge_dual = [index[tuple(sorted((dual[i], dual[j])))] for i, j in pairs]
wedge_weights = [add(awt[i], awt[j]) for i, j in pairs]


def wedge(a, b):
    return xor(
        1 << index[tuple(sorted((i, j)))]
        for i in bits(a) for j in bits(b) if i != j
    )


def covector(x):
    return xor(1 << wedge_dual[i] for i in bits(x))


def symplectic_quotient(orbit):
    """Return representatives in dual pairs and the coordinate projection."""
    todo = list(orbit)
    reps = []
    while todo:
        x = todo.pop(0)
        dx = covector(x)
        assert (dx & x).bit_count() % 2 == 0
        k = next((i for i, y in enumerate(todo) if (dx & y).bit_count() % 2), None)
        if k is None:
            continue
        y = todo.pop(k)
        dy = covector(y)
        assert (dy & y).bit_count() % 2 == 0
        reps.extend([x, y])
        for i, z in enumerate(todo):
            if (dx & z).bit_count() % 2:
                todo[i] ^= y
            if (dy & z).bit_count() % 2:
                todo[i] ^= x
    rows = [covector(reps[i ^ 1]) for i in range(len(reps))]
    proj = [xor(1 << j for j, r in enumerate(rows) if r >> i & 1)
            for i in range(len(pairs))]
    assert all(apply(proj, x) == 1 << i for i, x in enumerate(reps))
    for x in orbit:
        d = covector(x ^ apply(reps, apply(proj, x)))
        assert all((d & y).bit_count() % 2 == 0 for y in orbit)
    return reps, proj


def exterior_model():
    action = [[wedge(m[i], 1 << j) ^ wedge(1 << i, m[j]) for i, j in pairs]
              for m in ad]
    orbit = []

    def candidates():
        yield wedge(bivector(0, 2), bivector(0, 4))
        # The iterator also visits the generators appended during the loop.
        for v in orbit:
            for m in action:
                yield apply(m, v)

    for v in independent(candidates()):
        orbit.append(v)
    reps, proj = symplectic_quotient(orbit)
    assert (len(orbit), len(reps)) == (272, 246)
    weights = []
    for v in reps:
        w, = {wedge_weights[i] for i in bits(v)}
        weights.append(w)
    assert weights.count(xi) == 1
    matrices = [[apply(proj, apply(m, v)) for v in reps] for m in action]
    for m, q in zip(action, matrices):
        assert all(apply(proj, apply(m, v)) == apply(q, apply(proj, v))
                   for v in orbit)
    print("Generated space 272, quotient 246")
    return matrices, weights


def projection(matrices):
    def column(j, k):
        return xor(matrices[dual[i]][k] << (246 * r)
                   for i in range(26) for r in bits(ad[i][j]))
    p = [column(j, k) for j in range(26) for k in range(246)]
    assert rank(p) == 4096
    assert all(apply(p, v) == v for v in p)
    print("Projection rank 4096, idempotent")
    return p


def root_action(d, left, tensor, matrices):
    # Vectors in L tensor A tensor X are sets of triples with coefficient 1.
    out = set()
    for i, a, x in tensor:
        out.symmetric_difference_update((j, a, x) for j in bits(left[d][i]))
        out.symmetric_difference_update((i, b, x) for b in bits(ad[d][a]))
        out.symmetric_difference_update((i, a, y) for y in bits(matrices[d][x]))
    return out


def endpoints(letter, nu, matrices, weights, p):
    left, wt = (ad, awt) if letter == "A" else (matrices, weights)
    ids = [i for i, w in enumerate(wt) if w == nu]
    a, x = awt.index(theta), weights.index(xi)
    b, y = dual[a], x ^ 1
    assert p[a * 246 + x] == 1 << (a * 246 + x)
    assert p[b * 246 + y] == 1 << (b * 246 + y)
    pos = [i for i, w in enumerate(awt) if w > zero]
    neg = [dual[i] for i in pos]
    assert len(pos) == len(neg) == 12

    def verify(v, annihilators):
        parts = defaultdict(int)
        for i, u, k in v:
            parts[i] ^= 1 << (246 * u + k)
        assert all(apply(p, z) == z for z in parts.values())
        assert not any(root_action(d, left, v, matrices) for d in annihilators)

    def states(i):
        high = {(i, b, y)}
        for d in pos:
            high = root_action(d, left, high, matrices)
        low = high
        for d in neg:
            low = root_action(d, left, low, matrices)
        verify(high, pos)
        verify(low, neg)
        return high, low

    def coords(js):
        return xor(1 << ids.index(i) for i in js)

    def swap(v):
        if letter == "A":
            return coords(j for i, j, k in v if (i, k) == (a, x))
        return coords(k for i, j, k in v if (j, i) == (a, x))

    top, bottom = zip(*(states(i) for i in ids))
    assert all(coords(i for i, j, k in v if (j, k) == (a, x)) == 1 << u
               for u, v in enumerate(top))
    r = [swap(v) for v in top]
    t = [coords(i for i, j, k in v if (j, k) == (b, y)) for v in bottom]
    assert all(apply(t, z) == 1 << i for i, z in enumerate(t))
    socle = [apply(t, apply(r, z)) for z in t]
    return socle, top, bottom


def combination(columns, v):
    z = set()
    for i in bits(v):
        z.symmetric_difference_update(columns[i])
    return z


def gram(letter, u, v, weights):
    # Torus action in the same-type test for h1 and h2.
    wt = awt if letter == "A" else weights
    result = 0
    for i, j, k in u:
        r = dual[i] if letter == "A" else (i ^ 1)
        if (r, dual[j], k ^ 1) in v:
            a, b, c, _ = wt[i]
            result ^= ((a + b) % 2) | (((b + c) % 2) << 1)
    return result


def mixed(u, v, p):
    by_slot = defaultdict(list)
    for i, j, k in u:
        by_slot[dual[j], k ^ 1].append(i)
    return xor(p[i * 246 + x] for x, j, k in v for i in by_slot[j, k])


def check_families():
    if not __debug__:
        raise RuntimeError("run without -O")
    matrices, weights = exterior_model()
    p = projection(matrices)
    tau = (2, 0, 0, 0)
    reverse = (-2, 0, 0, 0)
    a = endpoints("A", zero, matrices, weights, p)
    z = endpoints("X", zero, matrices, weights, p)
    h = endpoints("X", tau, matrices, weights, p)
    l = endpoints("X", reverse, matrices, weights, p)
    for f, length in ((a, 2), (z, 6), (h, 2), (l, 2)):
        assert len(f[0]) == length and rank(f[0]) == length // 2
        assert all(apply(f[0], v) == 0 for v in f[0])
    print("Socle ranks 1 on A, 3 and 1 on the two X weight orbits")
    for letter, left, right in (("A", a, a), ("X", z, z), ("X", l, h)):
        assert not any(gram(letter, u, v, weights)
                       for u in left[2] for v in right[1])
    print("Both families separately have zero Gram pairing")
    return a, z, h, l, p


if __name__ == "__main__":
    check_families()

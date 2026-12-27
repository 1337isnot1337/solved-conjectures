"""Cross-check the tensor identities for types B3 and C3 in characteristic two.

Run with Python 3.10+ and no third-party packages. A bit mask describes a
column over F_2. All exterior products and matrix operations are exact.
"""
from itertools import combinations


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def add(columns):
    result = 0
    for column in columns:
        result ^= column
    return result


def image(columns, vector):
    return add(columns[i] for i in bits(vector))


def basis(columns):
    pivots = {}
    for vector in columns:
        remainder = vector
        while remainder:
            i = remainder.bit_length() - 1
            if i not in pivots:
                pivots[i] = remainder
                yield vector
                break
            remainder ^= pivots[i]


def tensor(a, b, width):
    return add(b << (width * i) for i in bits(a))


V = range(6)  # e1, f1, e2, f2, e3, f3
PAIRS = list(combinations(V, 2))
TRIPLES = list(combinations(V, 3))
SIZE = 6 * len(PAIRS)


def wedge(i, j):
    return 0 if i == j else 1 << PAIRS.index(tuple(sorted((i, j))))


def pair_dual(a):
    return add(wedge(PAIRS[k][0] ^ 1, PAIRS[k][1] ^ 1) for k in bits(a))


def primitive_basis():
    for i, j in PAIRS:
        if i ^ j != 1:
            yield wedge(i, j)
    yield wedge(0, 1) ^ wedge(2, 3)
    yield wedge(2, 3) ^ wedge(4, 5)


A = tuple(primitive_basis())
DUAL = tuple(pair_dual(a) for a in A[:-2]) + (A[-1], A[-2])


def action(a, v):
    out = 0
    for k in bits(a):
        i, j = PAIRS[k]
        if i ^ v == 1:
            out ^= 1 << j
        if j ^ v == 1:
            out ^= 1 << i
    return out


def bracket(a, b):
    out = 0
    for k in bits(b):
        i, j = PAIRS[k]
        out ^= add(wedge(r, j) for r in bits(action(a, i)))
        out ^= add(wedge(i, r) for r in bits(action(a, j)))
    return out


def on_tensor(a):
    """Diagonal Lie action on V tensor exterior square of V."""
    for i in V:
        for j in range(15):
            out = tensor(action(a, i), 1 << j, 15)
            out ^= tensor(1 << i, bracket(a, 1 << j), 15)
            yield out


def coupling(v, b):
    return add(tensor(action(a, v), bracket(d, b), 15)
               for a, d in zip(A, DUAL))


def exterior(v, b):
    return add(1 << TRIPLES.index(tuple(sorted((v, *PAIRS[j]))))
               for j in bits(b) if v not in PAIRS[j])


def gram_zero(columns):
    # In the tensor product of two copies of V (x) exterior^2 V the
    # Gram matrix permutes basis vectors. Check every ordered pair.
    mate = [15 * (v ^ 1) + PAIRS.index(tuple(sorted((i ^ 1, j ^ 1))))
            for v in V for i, j in PAIRS]
    dual = [SIZE * i + j for i in mate for j in mate]
    for column in columns:
        paired = add(1 << dual[i] for i in bits(column))
        if any((paired & other).bit_count() % 2 for other in columns):
            return False
    return True


def check():
    assert len(list(basis([3, 5, 6]))) == 2
    # The first basis element has its partner in position 15 on both sides.
    assert not gram_zero([1, 1 << (SIZE * 15 + 15)])
    for i, a in enumerate(A):
        for j, d in enumerate(DUAL):
            assert (a & pair_dual(d)).bit_count() % 2 == (i == j)
    for x in A:
        composite = add(bracket(A[i], A[j]) for i, j in combinations(range(14), 2)
                        if (x & pair_dual(bracket(DUAL[i], DUAL[j]))).bit_count() % 2)
        assert composite == 0
    P = [coupling(v, 1 << i) for v in V for i in range(15)]
    W = [exterior(v, 1 << i) for v in V for i in range(15)]
    domain = [tensor(1 << v, a, 15) for v in V for a in A]
    S = list(basis(image(P, x) for x in domain))
    assert len(list(basis(image(W, x) for x in domain))) == 20
    assert len(S) == 64 and len(list(basis(domain + S))) == 84
    assert all(image(P, x) == x and image(W, x) == 0 for x in S)
    rho = [list(on_tensor(a)) for a in A]
    assert all(image(P, image(d, s)) == image(d, s) for d in rho for s in S)
    columns = []
    for s in S:
        for v in V:
            columns.append(add(tensor(image(d, s), coupling(v, y), SIZE)
                               for d, y in zip(rho, DUAL)))
    assert len(list(basis(columns))) == 384
    assert gram_zero(columns)
    print("bracket composite 0, projection rank 64, map rank 384, Gram matrix 0")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()

"""Finite checks for eight-terms.md. Standard library only."""

from itertools import combinations, product
from math import comb
from random import Random


def indicator_pair(indices):
    # The constant shift of an indicator into the sum-zero hyperplane
    # is fixed across all ten letters. Set its final coordinate to zero
    # in the quotient. The sum condition recovers coordinate four.
    shifted = [int(i in indices) - int(i < 2) for i in range(5)]
    return tuple((a - shifted[4]) % 5 for a in shifted[:3])


alphabet = [indicator_pair(t) for t in combinations(range(5), 2)]
pair = {
    tuple((a + 3*b) % 5 for a, b in zip(v, w)): (i, j)
    for i, v in enumerate(alphabet) for j, w in enumerate(alphabet)
}
assert len(pair) == 100


def digits(t, radix, n):
    out = []
    for _ in range(n):
        t, d = divmod(t, radix)
        out.append(d)
    assert t == 0
    return out


def join(ds, radix):
    return sum(d * radix**i for i, d in enumerate(ds))


def label(letter, n):
    return [a for j in digits(letter, 10, n) for a in alphabet[j]]


def pack(letters, rows, radix, p, scale):
    columns = [join(col, p) for col in zip(*rows)]
    return join(letters, radix) + radix**len(letters) * join(
        columns, scale*p**len(letters)
    )


def split(value, n, radix, p, scale, width):
    top, low = divmod(value, radix**n)
    return digits(low, radix, n), digits(top, scale*p**n, width)


def advance(columns, p, rows, coeffs):
    for j, col in enumerate(columns):
        shift = sum(c*row[j] for c, row in zip(coeffs, rows))
        columns[j], rem = divmod(col-shift, p)
        assert rem == 0 and columns[j] >= 0


def test(n, samples):
    m = 10**n
    h = (9*m)**n * (9*5**n)**(3*n)
    u = 1
    while 7**u < m**n:
        u += 1
    total_range = (64*h)**n * (64*7**n)**u

    def inner(index):
        letters = digits(index, m, n)
        return pack(letters, [label(t, n) for t in letters], 9*m, 5, 9)

    def outer(index):
        ids = digits(index, m**n, n)
        return pack([inner(t) for t in ids], [digits(t, 7, u) for t in ids],
                    64*h, 7, 64)

    def recover_inner(value):
        lows, cols = split(value, n, 9*m, 5, 9, 3*n)
        words = [[], [], []]
        for low in lows:
            pairs = [pair[tuple(v % 5 for v in cols[j:j+3])]
                     for j in range(0, 3*n, 3)]
            x, y = [join(d, 10) for d in zip(*pairs)]
            z, rem = divmod(low-x-3*y, 5)
            assert rem == 0 and 0 <= z < m
            inputs = x, y, z
            for w, t in zip(words, inputs):
                w.append(t)
            advance(cols, 5, [label(t, n) for t in inputs], (1, 3, 5))
        assert not any(cols)
        return tuple(join(w, m) for w in words)

    def recover_outer(value):
        lows, cols = split(value, n, 64*h, 7, 64, u)
        words = [[], [], [], []]
        for low in lows:
            w = join([x % 7 for x in cols], 7)
            assert w < m**n
            tail, rem = divmod(low-inner(w), 7)
            assert rem == 0
            inputs = (w,) + recover_inner(tail)
            for word, t in zip(words, inputs):
                word.append(t)
            advance(cols, 7, [digits(t, 7, u) for t in inputs], (1, 7, 21, 35))
        assert not any(cols)
        return tuple(join(w, m**n) for w in words)

    count = 0
    for ids in samples:
        vals = tuple(map(outer, ids))
        assert min(vals) >= 0 and max(vals) < total_range
        value = sum(comb(7, i)*v for i, v in enumerate(vals))
        assert recover_outer(value) == ids
        count += 1
    return count


def check_planes():
    # Enumerate all count vectors without assuming any symmetry reduction.
    trials = 0
    for a in product(range(5), repeat=5):
        if max(a) != 4 or sum(a) != 11:
            continue
        trials += 1
        b = [0]*5
        for i, j in product(range(5), repeat=2):
            b[(i+2*j) % 5] += a[i]*a[j]
        assert max(b) > 25
    return trials


def samples(n):
    size = 10**(n**3)
    yield (size-1,)*4
    yield (0, size-1, size-1, 0)
    rng = Random(1234567)
    for _ in range(200):
        yield tuple(rng.randrange(size) for _ in range(4))


if __name__ == "__main__":
    assert len({sum(b*comb(7, i) for i, b in enumerate(t))
                for t in product(range(2), repeat=4)}) == 16
    print("Pair sums", len(pair), "plane cases", check_planes())
    print("Quadruples at n=1", test(1, product(range(10), repeat=4)))
    for n in (2, 3):
        print(f"Quadruples at n={n}", test(n, samples(n)))

"""Small exhaustive tests of the vector-space argument and a two-mark collision."""

from itertools import product


def coefficients():
    checked = 0
    for p in (2, 3, 5, 7):
        for length in range(2, 7):
            # Signed multiplicities left after reducing and cancelling.
            for residue in range(1, p):
                for row in product((residue, residue - p), repeat=length):
                    a = sum(x for x in row if x > 0)
                    b = -sum(x for x in row if x < 0)
                    if max(a, b) >= length:
                        continue
                    checked += 1
                    # At most length-1 terms per side. If the new block is
                    # counted negatively, switch sides before eliminating it.
                    if residue != 1:
                        assert residue == p - 1
                        a, b = b, a
                    assert length - 1 - b + (p - 1) * (length - 1 - a) < length
    return checked


def translates():
    checked = 0
    for p in (2, 3, 5):
        for m in range(2, 7):
            for row in product(range(p), repeat=m):
                weights = [sum((x + c) % p for x in row) for c in range(p)]
                for t in range(m):
                    sizes = [u for u in weights if u <= t]
                    assert len(sizes) <= 2
                    if len(sizes) == 2:
                        u, v = sizes
                        d = m - t
                        assert 2 * d * m <= (d + u) * (d + v)
                        checked += 1
    return checked


def collision():
    # At h=36 in characteristic three, start with independent b1,b2,n1,n2.
    # Coordinates 4,... represent the free elements of four successive blocks.
    h, m, w, cut = 36, 32, 27, 24
    lengths = (h, h - 2, h, h)
    dim = 4 + sum(n - 1 for n in lengths)
    units = [tuple(int(i == j) for i in range(dim)) for j in range(dim)]
    b1, b2, n1, n2 = units[:4]
    fresh = iter(units[4:])

    def total(*vectors):
        return tuple(sum(col) % 3 for col in zip(*vectors))

    def negative(v):
        return total(v, v)

    def block(n, z):
        base = [next(fresh) for _ in range(n - 1)]
        return base + [total(z, negative(total(*base)))]

    x = block(h, total(n1, negative(n2)))
    z = total(n1, negative(total(*x[:cut])))
    assert total(z, *x[:cut]) == n1
    assert total(z, *x[cut:], *x[cut:]) == n2
    y = block(h - 2, total(z, negative(b1), negative(b2)))
    assert total(*y, b1, b2) == z
    # A unit net mark coefficient of -1 should leave its mark unchosen.
    v1 = block(h, total(n1, b1))
    v2 = block(h, total(n2, b2))
    X = total(*x)
    Y = total(*y)
    Z = total(*x[:cut])
    assert total(X, n2) == n1 and total(Y, b1, b2, Z) == n1
    # Any word equal to n1 or n2 has constant counts mod 3 within
    # each listed class, by the private coordinates of the blocks.
    classes = [[b1], [b2], x[:cut], x[cut:], y, v1, v2]
    sums = [total(*c) for c in classes]
    best = [None, None]
    for counts in product(range(3), repeat=len(classes)):
        if counts[0] and counts[1]:
            continue
        terms = [v for count, v in zip(counts, sums) for _ in range(count)]
        if not terms:
            continue
        target = total(*terms)
        for i, n in enumerate((n1, n2)):
            if not counts[i] and target == n:
                size = sum(t * len(c) for t, c in zip(counts, classes))
                if best[i] is None or size < best[i]:
                    best[i] = size
    assert all(a is not None and a > m + w for a in best)
    return best


if __name__ == "__main__":
    print("mixed signed patterns:", coefficients())
    print("two-vector tests:", translates())
    print("shortest lengths at the two deletions:", collision())

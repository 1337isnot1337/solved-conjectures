"""Verify marked rectangles using the defining equations and integer products."""

from itertools import permutations, product

from check_trades import check_trade


def check_rectangle(rows, columns, label):
    left, right = [], []
    for i, j in product(range(2), repeat=2):
        cells = list(zip(rows[i], columns[j]))
        z, other = (label(x, y) for x, y in cells)
        assert z == other
        a, b = cells[0] + (z,), cells[1] + (z,)
        if i != j:
            a, b = b, a
        left.append(a)
        right.append(b)
    check_trade(left, right)
    return [len(set(part)) for part in zip(*(left + right))]


def check_group():
    # The whole noncommutative multiplication table of S3.
    def mul(x, y):
        return tuple(x[i] for i in y)

    group = list(permutations(range(3)))
    count = 0
    for g in group[1:]:
        inv = tuple(g.index(i) for i in range(3))
        rows = [(x, mul(x, g)) for x in group]
        columns = [(y, mul(inv, y)) for y in group]
        for r1, r2 in permutations(rows, 2):
            if set(r1) & set(r2):
                continue
            for c1, c2 in permutations(columns, 2):
                if set(c1) & set(c2):
                    continue
                check_rectangle((r1, r2), (c1, c2), mul)
                count += 1
    assert count > 0
    print("S3 ordered marked rectangles:", count)


def check_cubic():
    p, allowed = 11, {0, 1, 3, 4}
    assert all(a == b == c or (a + c - 2 * b) % p
               for a, b, c in product(allowed, repeat=3))

    def label(x, y):
        assert x[-1] == y[-1]
        assert all((b - a) % p in allowed for a, b in zip(x[:-1], y[:-1]))
        return ((x[0] + y[0]) % p,
                (x[1] + y[1] + x[0] * y[0] ** 2) % p,
                (x[2] + y[2] + x[1] * y[1] ** 2) % p)

    rows = [((a, 0, 0), (a, 2, 7)) for a in (0, 1)]
    columns = [((b, 4, 0), (b, 2, 7)) for b in (1, 4)]
    sizes = check_rectangle(rows, columns, label)
    assert sizes == [4, 4, 4]
    print("Delayed cubic rectangle, distinct labels per part:", sizes)


if __name__ == "__main__":
    check_group()
    check_cubic()

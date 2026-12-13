"""Check the multilinear scalar extraction in Section 2.3 on every basis tuple."""

from itertools import product


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def bracket(x, y):
    return tuple(a - b for a, b in zip(multiply(x, y), multiply(y, x)))


def scalar(x, z, b, c, e):
    h, k = bracket(multiply(x, z), b), bracket(c, e)
    hk, kh = multiply(h, k), multiply(k, h)
    tr = hk[0] + hk[3]
    if tuple(a + b for a, b in zip(hk, kh)) != (tr, 0, 0, tr):
        raise AssertionError((x, z, b, c, e))
    return tr


# Row-major entries. The x coordinate indexes the four coefficients of a
# functional. The ring need not contain these units, only span the space.
units = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
rows = set()
for args in product(units, repeat=4):
    row = tuple(scalar(x, *args) for x in units)
    rows.add(row)
    rows.add(tuple(-v for v in row))

if not rows.issuperset(units):
    raise AssertionError("The functional rows did not recover all four entries.")
print("Checked all 4^5 = 1024 basis tuples. Recovered all four coordinate functionals up to sign.")

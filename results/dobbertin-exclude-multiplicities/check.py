"""Replay the small witnesses, split-coordinate identities and moment arithmetic."""

from fractions import Fraction
from itertools import product
from pathlib import Path


def field(q, modulus):
    """Labels are binary polynomials, with the residue of X as generator."""
    size = q**5

    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x >= size:
                x ^= modulus
            y >>= 1
        return z

    def power(x, n):
        y = 1
        while n:
            if n & 1:
                y = mul(y, x)
            x = mul(x, x)
            n >>= 1
        return y

    # Every nonzero residue is a unit, since powers of X exhaust the list.
    values = {power(2, k) for k in range(size - 1)}
    assert values == set(range(1, size)) and power(2, size - 1) == 1
    base = {x for x in range(size) if power(x, q) == x}
    assert len(base) == q
    return mul, power, base


def witnesses(q, modulus):
    mul, power, base = field(q, modulus)
    d = q**4 + q**3 + q**2 + q - 1
    pending = {(a, b) for a in (0, 1) for b in base if a != b}
    for row in Path(__file__).with_name("FINITE.md").read_text().splitlines():
        if not row.startswith(f"| {q} |"):
            continue
        _, _, a, b, inputs, outputs, _ = row.split("|")
        a, b = int(a), int(b)
        x, y, z = map(int, inputs.split(","))
        u, v, w = map(int, outputs.split(","))
        assert len({x, y, z}) == 3 and max(x, y, z) < q**5
        assert (u, v, w) == tuple(power(i, d) for i in (x, y, z))
        assert x ^ y ^ z == a and u ^ v ^ w == b
        pending.remove((a, b))
    assert not pending
    print(f"q={q}: all {2*(q-1)} exceptional small targets covered")
    return mul, power, base


def split_checks(mul, power, base):
    # Every identity checked here has degree at most two in each X_i.
    # Testing on the full F_4 grid therefore suffices in characteristic two.
    def elementary(xs):
        e = [1] + [0]*len(xs)
        for x in xs:
            for j in range(len(xs), 0, -1):
                e[j] ^= mul(e[j-1], x)
        return e

    for xs in product(base, repeat=5):
        _, trace, e2, e3, _, _ = elementary(xs)
        ys = [mul(x, x ^ trace) for x in xs]
        _, trace_y, e2_y, *_ = elementary(ys)
        assert trace_y == 0 and e2_y == power(e2, 2) ^ mul(trace, e3)
        for j in base:
            # A(U+V)=X(Y_0+J) with the free common coefficients separated
            # by linearity. Check Tr(XU)=0 for Y_0=X(X+Tr X).
            rhs = [mul(x, y ^ j) for x, y in zip(xs, ys)]
            v = elementary(rhs)[1]
            assert elementary([mul(x, r ^ v) for x, r in zip(xs, rhs)])[1] == 0
    print("Split boundary: all 1024 coordinate tuples and four scalar choices")


def moment_checks():
    # Check the two polynomial identities by interpolation.
    # The first two sides have degree three. The second identity, after
    # clearing denominators, has degree six in q.
    for r in range(4):
        assert 6*r*r - 9*r + 4 - r**3 == (4-r)*(r-1)**2
    for q in range(2, 9):
        r = Fraction((q+1)**2, q)
        assert q**3*(r-4)*(r-1)**2 == (q**3-1)**2
    print("Sixth moment majorant and exceptional correction verified")


if __name__ == "__main__":
    moment_checks()
    witnesses(2, 0b100101)
    split_checks(*witnesses(4, 0b10000001001))

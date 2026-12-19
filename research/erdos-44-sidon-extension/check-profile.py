"""Finite consistency tests for retention.md and collision-count.md."""

from collections import Counter
from fractions import Fraction
from math import comb


def bernstein():
    # Build 400(2-r)(6-3r^2)^2 - 729(6-6r^2+2r^3)^2 from its factors.
    coeff = [0] * 7
    for multiplier, base in [([800, -400], [6, 0, -3]),
                             ([-729], [6, 0, -6, 2])]:
        for i, a in enumerate(multiplier):
            for j, b in enumerate(base):
                for k, c in enumerate(base):
                    coeff[i + j + k] += a * b * c
    minima = []
    for quarter in range(4):
        # Substitute r=(quarter+x)/4, then use the degree-six Bernstein basis.
        power = [
            sum(Fraction(coeff[i] * comb(i, j) * quarter**(i-j), 4**i)
                for i in range(j, 7))
            for j in range(7)
        ]
        basis = [sum(Fraction(comb(k, j), comb(6, j)) * power[j]
                     for j in range(k + 1)) for k in range(7)]
        minima.append(min(basis))
    assert minima == [Fraction(334431, 1024), Fraction(2379, 320),
                      Fraction(1431, 16), Fraction(539991, 1024)]
    print("Bernstein minima:", *(str(v) for v in minima))


def field_check(q, modulus=0):
    """For binary fields modulus is an irreducible polynomial in bit notation."""
    def add(a, b):
        return a ^ b if modulus else (a + b) % q

    def neg(a):
        return a if modulus else -a % q

    def mul(a, b):
        if not modulus:
            return a * b % q
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= modulus
        return r

    def square(a):
        return mul(a, a)

    inv = {a: next(b for b in range(1, q) if mul(a, b) == 1)
           for a in range(1, q)}

    def div(a, b):
        return mul(a, inv[b])

    # Homogeneous point c has coordinates (a,1,c). None denotes infinity.
    points = [*range(q), None]
    counts = Counter()
    for a in range(1, q):
        for c in range(1, q):
            v = neg(add(a, c))
            w = neg(add(1, c))
            if not all([v, w, add(a, 1), add(add(a, 1), c)]):
                continue
            assert mul(v, w) != a

            def partner(x):
                if x is None:
                    return div(a, v)
                den = add(1, neg(div(mul(v, x), a)))
                return None if not den else div(add(w, neg(x)), den)

            fibers = {}
            for x in points:
                y = partner(x)
                assert x == partner(y)
                if x is None or y is None:
                    z = None
                else:
                    z = div(mul(x, y), a)
                    assert add(x, y) == add(mul(v, z), w)
                fibers.setdefault(z, []).append(x)
            for z in [0, neg(1), None]:
                assert set(fibers[z]) == {z, partner(z)}
                assert len(fibers[z]) == 2
            assert max(map(len, fibers.values())) == 2

            if modulus:
                t = div(w, v)
                mu = div(a, square(v))
                root = next(x for x in range(q) if square(x) == mul(mu, t))
                simple = add(mu, root)
                assert simple != 0
                for z in range(q):
                    if z == t:
                        continue
                    pole = add(z, t)
                    h = div(root, pole)
                    raw = div(mul(a, z), square(add(mul(v, z), w)))
                    assert add(raw, add(square(h), h)) == div(simple, pole)
                counts[t, simple] += 1
            else:
                lead = square(v)
                linear = (2 * v * w - 4 * a) % q
                constant = square(w)
                assert (linear**2 - 4 * lead * constant) % q
                counts[div(linear, lead), div(constant, lead)] += 1
    assert 0 < max(counts.values()) <= 4
    return sum(counts.values()), max(counts.values())


if __name__ == "__main__":
    bernstein()
    for field in [(7,), (13,), (29,), (8, 0b1011), (16, 0b10011), (32, 0b100101)]:
        count, maximum = field_check(*field)
        print(f"q={field[0]}, {count} points, maximum class size {maximum}")

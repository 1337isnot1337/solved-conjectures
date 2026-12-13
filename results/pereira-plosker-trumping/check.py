"""Finite exact diagnostics for the two explicit constructions."""

from fractions import Fraction as Q


def check_triangles(last):
    positive = negative = Q(1)
    signed = absolute = Q(1)
    derivative = Q(-1)
    for k in range(2, last + 1):
        length = 4**k
        delta = Q(1, 1 << (k - 1).bit_length())
        step = (-1)**k * delta / length**2
        cumulative = Q(0)
        old_signed, old_absolute = signed, absolute
        for n in range(length, 3 * length):
            coefficient = step if n < 2 * length else -step
            assert (1 << n) % coefficient.denominator == 0
            if coefficient > 0:
                positive += coefficient
            else:
                negative -= coefficient
            derivative += n * coefficient
            cumulative += coefficient
            signed += cumulative
            absolute += abs(cumulative)
            assert signed >= 1
        assert cumulative == 0
        assert signed - old_signed == (-1)**k * delta
        assert absolute - old_absolute == delta
        assert positive == negative and derivative == -signed
    print(f"{last - 1} blocks: mass per sign {positive}, "
          f"slope {-derivative}, absolute triangle sum {absolute}")


def check_catalyst(last):
    # x = 10 equal entries. y has weights 1/5 and 1/20.
    x = [Q(1, 10)] * 10
    y = [Q(1, 5)] * 3 + [Q(1, 20)] * 8
    assert sum(x) == sum(y) == 1 and len(x) < len(y)
    u = [5 * (sum(v for v in y if v >= p) - sum(v for v in x if v >= p))
         for p in (Q(1, 5), Q(1, 10), Q(1, 20))]
    assert u == [3, -2, 0]

    # R = 2, B_0(w) = 1 / (1 - 2w/3).
    b = [Q(2, 3)**n for n in range(last + 1)]
    ell = [Q(1)]
    d = [Q(1)]
    for n in range(1, last + 1):
        q = sum(ell[j] * b[n - j] for j in range(n))
        multiplicity = (2**n * q) // 1 + 1
        ell.append(Q(multiplicity, 2**n) - q)
        assert 0 < ell[n] <= Q(1, 2**n)
        d.append(sum(ell[j] * b[n - j] for j in range(n + 1)))
        assert d[n] * 2**n == multiplicity
        assert u[0] * d[n] + u[1] * d[n - 1] > 0
    assert 1 < sum(d) < 6
    print(f"{last + 1} exact catalyst coefficients through degree {last}")


if __name__ == "__main__":
    check_triangles(7)
    check_catalyst(64)

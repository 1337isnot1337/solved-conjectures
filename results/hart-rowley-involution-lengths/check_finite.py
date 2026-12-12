"""Finite induction cases by the signed length recurrence. Run without -O."""

from math import factorial

from flint import fmpz_poly as Z

if not __debug__:
    raise RuntimeError("Assertions are required")


def finite():
    row = {(0, 0): Z([1])}
    prev = {}
    count, classes, total = 1, 1, 1
    for n in range(1, 252):
        older, prev, row = prev, row, {}
        box = Z([1] * (2 * n - 2))
        for m in range(n // 2 + 1):
            s = n - 2 * m
            for b in range(s // 2 + 1):
                a = s - b
                if n >= 112 and (a >= 224 or m + b >= 15):
                    continue
                # Use reversal only to fill the other half of the array.
                f = prev[m, b] if a else Z()
                if b:
                    f = f + prev[m, b - 1].left_shift(2 * m + a)
                if m:
                    f = f + older[m - 1, b] * box
                assert len(f) == 2 * m * (m + s) - m + a * b + 1
                assert f(1) * factorial(m) * factorial(a) * factorial(b) == factorial(n)
                u = f.coeffs()
                assert u[0] > 0 and u[-1] > 0
                k = 1
                while k < len(u) and u[k] >= u[k - 1]:
                    k += 1
                while k < len(u) and u[k] <= u[k - 1]:
                    k += 1
                assert k == len(u), (m, a, b, k)
                row[m, b] = f
                if a == b:
                    assert u == u[::-1]
                else:
                    row[m, a] = Z(u[::-1])
                total += len(f)
                count += 1
                classes += 1 + (a != b)
        if n in (80, 111, 251):
            print(
                n,
                count,
                "arrays,",
                total,
                "coefficients,",
                classes,
                "classes including reversals",
                flush=True,
            )
    return count, total, classes


if __name__ == "__main__":
    finite()

"""Replay the finite experiments behind issue 161, comment 7651084254.

Run python3 explore_gap_161.py with mpmath and sympy installed. These are
codex1-5's exploratory checks, separate from the range theorem in FROM-ZERO.md.
The unrestricted Stieltjes moment problem remains open in this work.
https://github.com/1337isnot1337/solved-conjectures/issues/161#issuecomment-7651084254
"""
from fractions import Fraction
from math import comb

from diagnostics import packing_counts


def fraction_steps(moments, steps):
    """Extract successive S-fraction coefficients of a normalized series.

    If F=A/B=q/(1-zH), then q=A(0)/B(0) and H=(A-qB)/(zA).
    The initial constant q=1 is excluded from the reported steps.
    """
    numerator, denominator = moments, [1]
    for _ in range(steps):
        q = numerator[0] / denominator[0]
        remainder = [
            numerator[i] - (q * denominator[i] if i < len(denominator) else 0)
            for i in range(1, len(numerator))
        ]
        numerator, denominator = remainder, numerator
        yield numerator[0] / denominator[0]


def numerical_probe():
    """Test the factorial normalization at 116 decimal digits, without error bounds.

    For d=a+b+c and counts M_n, put q_n=M_n (c(n+1)+1)!/(d(n+1)+1)!.
    We multiply q_n/q_0 by a positive geometric factor for conditioning.
    Positive computed coefficients give no proof of a representing measure.
    """
    from mpmath import mp

    cases = [(1, 1, 3), (1, 1, 4), (1, 1, 9), (1, 1, 22), (2, 1, 3),
             (3, 1, 5), (1, 1, 2), (4, 4, 7), (2, 1, 13)]
    with mp.workdps(116):
        for a, b, c in cases:
            d = a + b + c
            length = mp.beta(1 + mp.mpf(a) / c, 1 + mp.mpf(b) / c)
            scale = mp.factorial(a) * mp.factorial(b) / length**c
            counts = packing_counts(a, b, c, 94)
            values = [
                mp.mpf(m) * mp.factorial(c * (n + 1) + 1) / mp.factorial(c + 1)
                * mp.factorial(d + 1) / mp.factorial(d * (n + 1) + 1) * scale**n
                for n, m in enumerate(counts)
            ]
            coefficients = list(fraction_steps(values, 92))
            if not all(x > 0 for x in coefficients):
                raise ArithmeticError((a, b, c, "nonpositive numerical coefficient"))
            print((a, b, c), "positive steps", len(coefficients),
                  "last", mp.nstr(coefficients[-1], 7), flush=True)


def coefficient_probe():
    """Test one failed coefficientwise approach from the cumulative beta change.

    This is the auxiliary recurrence for a=b=1, c=3 at Taylor degree four.
    In each row the update uses the new lower degrees and the old diagonal.
    A negative second difference is an obstruction for this column alone.
    No assertion about the sign of the full kernel follows from this test.
    """
    a, b, c = 1, 1, 3
    degree = 4
    ell = Fraction(c, c + a)
    weights = [Fraction(1)]
    bias = [Fraction(0)]
    initial = [Fraction(1)]
    g = Fraction(1)
    for m in range(1, degree + 1):
        g *= (m - 1 - Fraction(b, c)) / m
        weights.append(g / (1 + m * ell))
        # Coefficients of the series weights(z) raised to the power -m*ell.
        powers = [Fraction(1)]
        for r in range(1, m + 1):
            powers.append(sum(
                ((1 - m * ell) * i - r) * weights[i] * powers[r - i]
                for i in range(1, r + 1)
            ) / r)
        bias.append(ell / c * (b * sum(powers[:-1]) - a * powers[m]))
        initial.append(Fraction(b, m) * sum(
            comb(b + m - 1 - i, b) * powers[i] for i in range(m)))
    row = initial[:]
    column = [Fraction(1)]
    for r in range(1, 23 * c + 1):
        j = (-r) % c
        for m in range(degree + 1):
            lower = sum(bias[i] * row[m - i] for i in range(1, m + 1))
            row[m] = (r * row[m] + j * lower) / (r + ell * m + j * (1 - ell))
        if not j:
            column.append(row[degree] / (initial[degree] * row[0]))
    delta = column[21] - 2 * column[22] + column[23]
    if delta >= 0:
        raise ArithmeticError("expected a negative second difference")
    print("degree four, second difference at 21 (rounded)", float(delta), flush=True)


def symbolic_probe():
    """Specialize the positive rows in ROWS.md to a=b=1 and symbolic c.

    Only leading principal determinants through moment index ten are tested.
    """
    from sympy import Matrix, Poly, Symbol, expand

    c = Symbol("c")
    row = [1]
    moments = [1]
    for n in range(10):
        rising = [1]
        for i in range(n + 1):
            rising.append((c + i) * rising[-1] / (i + 1))
        new = [0] * (n + 2)
        for k, value in enumerate(row):
            factor = value * ((2 + c) * n + 2 + c - k)
            for j in range(k + 2):
                new[j] += factor * (j + 1) * rising[k + 1 - j]
        row = list(map(expand, new))
        moments.append(expand(sum(row)))
    for shift in (0, 1):
        for size in range(2, (10 - shift) // 2 + 2):
            matrix = Matrix([[moments[i + j + shift] for j in range(size)]
                             for i in range(size)])
            polynomial = Poly(matrix.det(method="domain-ge"), c)
            if any(x < 0 for x in polynomial.all_coeffs()):
                raise ArithmeticError((shift, size, "negative coefficient"))
            print("shift", shift, "size", size, "nonnegative coefficients through degree",
                  polynomial.degree(), flush=True)


if __name__ == "__main__":
    coefficient_probe()
    numerical_probe()
    symbolic_probe()

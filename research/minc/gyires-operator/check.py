"""Exact arithmetic checks for the operator radius proof. Run with Python 3."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial


def log_bound(x):
    return x**2 / 2 - x**3 / 3 + x**4 / 4


def exp_bound(x):
    return 1 + x + x**2 / (2 * (1 - x / 3))


def constants():
    assert log_bound(F(1, 15)) < F(1, 465)
    for n, factor in [(2, 2), (7, 2), (8, 1), (100, 1)]:
        assert 16 * (exp_bound(F(n, 465)) - 1) < F((n - 1) * factor, 25)
    assert exp_bound(F(1, 22)) < F(21, 20)
    assert log_bound(F(1, 3)) < F(47, 1000)
    assert 4 * (F(1, 3) + F(1, 81)) > F(11, 8)
    assert F(47, 1000) - F(11, 96) < -F(1, 15)
    assert sum(F(1, factorial(k)) for k in range(6)) > F(27, 10)
    assert exp_bound(F(1, 2)) ** 2 < F(11, 4)
    assert F(27, 10) ** 6 > F(16000, 99)
    assert F(27, 10) ** 14 > 10**6
    assert F(14, 25) * F(21, 20)**2 / 16 + F(1, 1000) < F(1, 25)
    w = F(1, 15)
    assert F(21, 320) < w
    squared = [0, 0, F(1, 4), F(1, 9), F(1, 64), F(1, 36), F(1, 25), F(3, 2)]
    assert (sum(b * factorial(k) * w**k for k, b in enumerate(squared))
            + F(1, 10**6) / (1 - w)) < F(14, 25) * w**2
    print("Scalar and order cutoffs passed")


def series():
    # Dicts represent polynomials in v = 1/sqrt(p). Check h' = (log h)' h.
    coefficients = [{0: F(1)}]
    for n in range(1, 7):
        row = {}
        for k in range(2, n + 1):
            for degree, value in coefficients[n - k].items():
                j = degree + k - 2
                row[j] = row.get(j, 0) + (-1)**(k + 1) * value / n
        coefficients.append(row)
    assert coefficients == [
        {0: 1}, {}, {0: F(-1, 2)}, {1: F(1, 3)},
        {0: F(1, 8), 2: F(-1, 4)}, {1: F(-1, 6), 3: F(1, 5)},
        {0: F(-1, 48), 2: F(13, 72), 4: F(-1, 6)},
    ]
    print("Taylor coefficients through six passed")


def permanent(a):
    table = {0: F(1)}
    for row in a:
        new = {}
        for mask, val in table.items():
            for j, x in enumerate(row):
                bit = 1 << j
                if mask & bit == 0:
                    new[mask | bit] = new.get(mask | bit, 0) + val * x
        table = new
    return table[(1 << len(a)) - 1]


def matrices():
    count = 0
    for n in range(2, 8):
        d = F(factorial(n), n**n)
        for shift in range(1, n):
            # A = 3J/4 + (I + 2P)/12, with P a cyclic shift.
            a = [[F(3, 4*n) + F(int(i == j) + 2*int((i+shift) % n == j), 12)
                  for j in range(n)] for i in range(n)]
            gram = [[sum(x*y for x, y in zip(row, col)) for col in a] for row in a]
            t = [[x - F(1, n) for x in row] for row in gram]
            trace = sum(t[i][i] for i in range(n))
            value = permanent(gram)
            assert d*value < permanent(a)**2
            assert value < d*(1 + 2*trace/25)
            expanded = F(1)
            for k in range(1, n + 1):
                subsets = list(combinations(range(n), k))
                term = sum(permanent([[t[i][j] for j in cols] for i in rows])
                           for rows in subsets for cols in subsets)
                assert term >= 0 and (k != 1 or term == 0)
                expanded += F(n**k * factorial(n-k), factorial(n)) * term
            assert d * expanded == value
            count += 1
    print(f"Gram comparison and subpermanent expansion passed on {count} examples")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    constants()
    series()
    matrices()

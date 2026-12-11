"""Finite exact checks for the clique ratio note. No third-party dependencies."""

from fractions import Fraction
from itertools import combinations_with_replacement, product


def check_rectangles():
    # u = (1,2)/3 and v = (1,2,3)/6. Entries are twice W and four times A, B.
    rows = (1, 2)
    cols = (1, 2, 3)
    row_pairs = list(combinations_with_replacement(range(2), 2))
    checked = 0
    for w in product(range(3), repeat=6):
        lhs = 8 * sum(rows[i] * cols[j] * w[3 * i + j]
                      for i in range(2) for j in range(3))
        # Each supported rectangle requires 4A + 4B >= sum(2W) - 4.
        constraints = []
        for j, l in combinations_with_replacement(range(3), 2):
            required = []
            for idx, (i, k) in enumerate(row_pairs):
                corners = [w[3 * r + c] for r in (i, k) for c in (j, l)]
                if min(corners) > 0:
                    required.append((idx, sum(corners) - 4))
            factor = cols[j] * cols[l] * (1 if j == l else 2)
            constraints.append((factor, required))
        for a in product(range(5), repeat=3):
            # Multiply the desired inequality by 144 and take the least B.
            rhs = 144 + 4 * (a[0] + 4 * a[1] + 4 * a[2])
            for factor, required in constraints:
                b = 0
                for idx, bound in required:
                    b = max(b, bound - a[idx])
                rhs += factor * b
            if lhs > rhs:
                raise ArithmeticError((w, a, lhs, rhs))
            checked += 1
    return checked


def check_bound():
    # Substituting t^2 = 45E/q, the scaled slack is (1-t)^2 (1+2t).
    coefficients = [0] * 4
    for i, c in enumerate((1, -2, 1)):
        for j, d in enumerate((1, 2)):
            coefficients[i + j] += c * d
    if coefficients != [1, 0, -3, 2]:
        raise ArithmeticError(coefficients)
    upper = Fraction(1, 8 * 9) + Fraction(1, 270)
    if upper != Fraction(19, 1080) or Fraction(1, 56) - upper != Fraction(1, 3780):
        raise ArithmeticError(upper)
    return upper


if __name__ == "__main__":
    print(f"{check_rectangles()} rectangle checks passed")
    print(f"Nine-cover upper coefficient {check_bound()} is below 1/56")

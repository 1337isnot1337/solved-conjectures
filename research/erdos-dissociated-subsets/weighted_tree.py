"""Rational checks for the two finite sums in WEIGHTED-TREE.md."""
from fractions import Fraction


def budget(q, h):
    total = Fraction(1, 4)  # Tail over n > 32 in (5).
    for n in range(2, 33):
        charges = [q*h*j//n if n > h else 0 for j in range(n)]
        t = 2*sum(Fraction(1, 2**a) for a in charges[:-1])
        assert 2 <= t <= 2*n
        # No s > 7 can improve on s = 6 for t <= 64.
        psi = min(s - 1 + t/2**s for s in range(1, 8))
        total += psi / (n*(n-1))
    return total


if __name__ == "__main__":
    for q, h, expected, goal in (
        (1, 4, Fraction(18102152886782903, 9241827385190400), 2),
        (2, 3, Fraction(3670752990801707, 2053739418931200), Fraction(20, 11)),
    ):
        cost = budget(q, h)
        assert cost == expected and cost < goal
        print(f"B({q},{h}) <= {cost} < {goal}")

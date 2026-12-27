#!/usr/bin/env python3
"""Exact check of the inequalities (5) in PROOF.md for s = 15, k = 17 and r = 17, ..., 399.

Each line of constants.tsv holds r and the numerators of q, alpha, beta over 4000. Only the standard library is used.
"""
from fractions import Fraction
from pathlib import Path

S, K, LAST, DEN = 15, 17, 399, 4000


def holds(r, q, alpha, beta):
    if not (0 < q <= Fraction(1, 2) and 0 < alpha < 1 and 0 < beta < 1):
        return False

    def phi(z, m0):
        return (4 * m0 - 2 * S + 1) * z**m0 + 4 * z ** (m0 + 1) / (1 - z)

    xi = max(alpha**K, beta**r)
    lam = (2 * r - S) * (phi(alpha, K) + phi(beta, r)) / (1 - xi)
    return (q <= alpha * (1 - (1 + Fraction(2, K)) * lam)
            and 1 - q <= beta * (1 - (1 + Fraction(2, r)) * lam))


def main():
    rows = [tuple(map(int, line.split("\t")))
            for line in Path(__file__).with_name("constants.tsv").read_text().splitlines()]
    assert [row[0] for row in rows] == list(range(K, LAST + 1)), "every r from 17 to 399 must occur once"
    for r, q, a, b in rows:
        assert holds(r, *(Fraction(x, DEN) for x in (q, a, b))), f"inequality (5) fails for r = {r}"
    # controls: the test must be able to fail
    r, q, a, b = rows[0]
    assert not holds(r, Fraction(q, DEN), Fraction(q, DEN), Fraction(b, DEN))
    assert not holds(r, Fraction(q, DEN), Fraction(a, DEN), 1 - Fraction(q, DEN))
    print(f"PASS: inequalities (5) hold for all {len(rows)} values of r from {K} to {LAST}")


if __name__ == "__main__":
    main()

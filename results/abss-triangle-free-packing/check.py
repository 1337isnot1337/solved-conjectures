"""Finite consistency checks for the triangle-free packing proof. Standard library only."""

from fractions import Fraction
from itertools import product
from math import prod


def check_powers():
    # Exponents of d. Strict gaps absorb constant and polylogarithmic factors.
    B, q, K, b, rho, theta, L, eta, nu, gamma, rounds = map(
        Fraction, ("3", "-1", ".0001", ".005", "-.01", "-.125", ".02",
                   "-.19", "-.27", "-.21", ".13"))
    assert -theta < rounds and rounds + eta < 3 * rho
    assert 1 + q + K - rho < L
    assert max(2 * theta + L + 2 * K, gamma + 2 * K, nu) < eta
    assert theta + 3 * K + 1 + 2 * q - rho < eta
    norms = (2 * K - q - B/2, 2 * K + (1-B)/2,
             2 * K + q + Fraction(1, 2), 2 * K + 1 - B/2)
    assert max(norms) < Fraction("-.45") < nu
    assert 2 * gamma + 2 * q + B > Fraction(".5")
    assert 2 * theta + L < gamma
    assert b > 4 * K and b + 2 * K + 1 + rho + q < 0
    assert 2 * B + 100 * (2 * b - B - rho) < -100
    assert Fraction(1280, 10**8) < Fraction(1, 1000)
    assert (Fraction(9, 10) - Fraction(1, 16))**2 > Fraction(51, 100)
    assert 4 * 16**2 * 2 < 10**5


def test_cycle(length):
    # Two copies. Each group contains the corresponding vertices of the two copies.
    rows = range(2 * length)

    def labels(x):
        return (x - x % 2, x - x % 2 + 1)

    def forbidden(i, j):
        return i is not None and j is not None and (i + j) % 3 == 0

    edges = [(x, (x + 2) % len(rows)) for x in rows]
    neighbors = {x: ((x - 2) % len(rows), (x + 2) % len(rows)) for x in rows}
    choices = {x: (None, *labels(x)) for x in rows}
    # Denominator 12, activation 1/3. Conditional proposal matrices are doubly stochastic.
    masses = {x: (8, 1, 3) if x % 2 == 0 else (8, 3, 1) for x in rows}
    total = 12 ** len(rows)
    cells = [(x, i) for x in rows for i in labels(x)]
    cross = [((x, i), (y, j)) for x, y in edges for i in labels(x) for j in labels(y)]
    same = [((x, i), (x, j)) for x, i in cells for j in labels(x)]
    singles = dict.fromkeys(cells, 0)
    pairs = dict.fromkeys(cross + same, 0)
    for outcome in product(range(3), repeat=len(rows)):
        prob = prod(masses[x][v] for x, v in enumerate(outcome))
        offer = [choices[x][v] for x, v in enumerate(outcome)]
        live = {(x, i) for x, i in cells
                if all(not forbidden(i, offer[z]) for z in neighbors[x])}
        for cell in live:
            singles[cell] += prob
        for pair in pairs:
            if pair[0] in live and pair[1] in live:
                pairs[pair] += prob

    for (x, i), (_, j) in same:
        # Direct intersection of the two lists of safe proposals at each neighbor.
        safe = [sum(m for a, m in zip(choices[z], masses[z])
                    if not forbidden(i, a) and not forbidden(j, a)) for z in neighbors[x]]
        assert pairs[(x, i), (x, j)] * 12**2 == total * prod(safe)
    failures = sum(pairs[a, b] * total != singles[a] * singles[b] for a, b in cross)
    print(f"C{length} x 2: {3**len(rows)} outcomes, {len(same)} common-row identities,"
          f" {failures}/{len(cross)} adjacent-cell factorizations fail")
    return failures


if __name__ == "__main__":
    check_powers()
    assert test_cycle(4) == 0
    assert test_cycle(3) > 0
    print("Power margins and finite product checks passed.")

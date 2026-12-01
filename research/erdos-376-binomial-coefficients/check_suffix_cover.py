"""Certify residue covers and their propagation to all larger comparable tails."""
from fractions import Fraction
from math import gcd


def log_interval(base):
    """Bound log(base) by a rational truncation of 2*atanh((base-1)/(base+1))."""
    z = Fraction(base - 1, base + 1)
    terms = 72
    lower = 2 * sum(z ** (2*j + 1) / (2*j + 1) for j in range(terms))
    error = 2 * z ** (2*terms + 1) / ((2*terms + 1) * (1-z*z))
    return lower, lower + error


def verify_log_approximation():
    lo5, hi5 = log_interval(5)
    lo7, hi7 = log_interval(7)
    c, d = 215075, 260039
    eps = Fraction(1, 2 * 100000 * d)
    assert gcd(c, d) == 1 and d > 100000
    assert Fraction(c, d) - eps < lo5 / hi7 <= hi5 / lo7 < Fraction(c, d) + eps


def verify_gap(i, j, bound):
    """Check the finite range justified by the two-logarithm lemma in the note."""
    assert 0 < bound <= 10**20
    limit = (2*260039 + 1) * bound
    q_values = []
    q = 7**j
    while q <= limit:
        q_values.append(q)
        q *= 7
    p = 5**i
    while p <= limit:
        assert all(abs(p-q) >= bound for q in q_values)
        p *= 5


def covered_sums(i, j, modulus, allowed):
    """Bit s of row r records a decomposition s=x+y with x equal to r mod m."""
    rows = [1] + [0] * (modulus-1)
    total = 0
    for base, depth in ((5, i), (7, j)):
        for position in range(depth):
            weight = base**position
            change = weight if base == 5 else 0
            for _ in range(base//2):
                rows = [row | (rows[(r-change) % modulus] << weight)
                        for r, row in enumerate(rows)]
                total += weight
    covered = (1 << (total+1))-1
    for shift in range(modulus):
        valid = 0
        for a in allowed:
            valid |= rows[(a-shift) % modulus]
        covered &= valid
    return covered, total


if __name__ == "__main__":
    verify_log_approximation()
    ternary = {0}
    for k in range(4):
        ternary |= {d + 3**k for d in ternary}
    for m, allowed, fringe in [(81, ternary, 112143), (9, {0}, 112205)]:
        covered, total = covered_sums(9, 7, m, allowed)
        core_size = total+1-2*fringe
        core_mask = ((1 << core_size)-1) << fringe
        assert total == 1388333
        assert covered & core_mask == core_mask
        assert covered >> (fringe-1) & 1 == 0
        verify_gap(9, 7, 4*fringe)
        print(f"mod {m}: covered [{fringe},{total-fringe}], all future gaps verified")

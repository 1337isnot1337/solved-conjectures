"""Certify the sextic candidate list and the Frobenius fixed-point counts."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb


def passes_trace_bounds(coefficients, horizon=32):
    """Necessary integer bounds for a reciprocal sextic of measure <= sqrt(2)."""
    powers = [6]
    for j in range(1, 3 * horizon + 1):
        # Newton's identities for the power sum of the six roots.
        value = -sum(coefficients[k] * powers[j - k]
                     for k in range(1, min(j, 7)))
        if j <= 6:
            value -= j * coefficients[j]
        powers.append(value)
        if j <= horizon and value**2 > comb(6, 1)**2 * 2**j:
            return False
        if j % 2 == 0 and j // 2 <= horizon:
            t = j // 2
            pairs = (powers[t]**2 - powers[2*t]) // 2
            if pairs**2 > comb(6, 2)**2 * 2**t:
                return False
        if j % 3 == 0:
            t = j // 3
            triples = (powers[t]**3 - 3*powers[t]*powers[2*t] + 2*powers[3*t]) // 6
            if triples**2 > comb(6, 3)**2 * 2**t:
                return False
    return True


def divides(divisor, polynomial):
    """Test a monic divisor by integer long division, leading term first."""
    remainder = list(polynomial)
    for i in range(len(polynomial) - len(divisor) + 1):
        coefficient = remainder[i]
        for j, term in enumerate(divisor):
            remainder[i + j] -= coefficient * term
    return not any(remainder)


def check_polynomials():
    cyclotomic = [
        (1, -1), (1, 1), (1, 1, 1), (1, 0, 1), (1, 1, 1, 1, 1),
        (1, -1, 1), (1,)*7, (1, 0, 0, 0, 1), (1, 0, 0, 1, 0, 0, 1),
        (1, -1, 1, -1, 1), (1, 0, -1, 0, 1),
        (1, -1, 1, -1, 1, -1, 1), (1, 0, 0, -1, 0, 0, 1),
    ]
    survivors = []
    candidates = 0
    for a, b, c in product(range(-8, 9), range(-21, 22), range(-28, 29)):
        coefficients = (1, a, b, c, b, a, 1)
        if not passes_trace_bounds(coefficients):
            continue
        candidates += 1
        if not any(divides(poly, coefficients) for poly in cyclotomic):
            survivors.append((a, b, c))
    assert candidates == 61
    assert survivors == [(0, -1, -1), (0, -1, 1)]
    print("41667 sextics, 61 passing the trace bounds, two noncyclotomic candidates.")


def check_frobenius():
    cubic = Counter()
    sextic = Counter()
    for permutation in permutations(range(3)):
        fixed = [i for i in range(3) if permutation[i] == i]
        cubic[len(fixed)] += 1
        for signs in product((0, 1), repeat=3):
            if sum(signs) % 2 == 0:
                sextic[2 * sum(signs[i] == 0 for i in fixed)] += 1
    assert cubic == {0: 2, 1: 3, 3: 1}
    assert sextic == {0: 14, 2: 9, 6: 1}
    print("Root counts in the cubic and sextic permutation actions:", cubic, sextic)


def log_bounds(value):
    """Bound log(value) by the positive atanh series and its geometric tail."""
    z = (value - 1) / (value + 1)
    total = 2 * sum(z**j / j for j in range(1, 41, 2))
    return total, total + 2 * z**41 / (41 * (1 - z*z))


def measure_bounds(coefficients):
    """Bracket the distinguished real root in (1,2) by rational bisection."""
    lo, hi = Fraction(1), Fraction(2)
    for _ in range(50):
        mid = (lo + hi) / 2
        value = 0
        for term in coefficients:
            value = value * mid + term
        if value > 0:
            hi = mid
        else:
            lo = mid
    log_two_lo, log_two_hi = log_bounds(Fraction(2))
    return log_bounds(lo)[0] / log_two_hi, log_bounds(hi)[1] / log_two_lo


def check_crossings():
    polynomials = {
        2: (1, -1, -1),
        3: (1, 0, -1, -1),
        4: (1, -1, -1, -1, 1),
        6: (1, 0, -1, -1, -1, 0, 1),
        8: (1, 0, 0, -1, -1, -1, 0, 0, 1),
        10: (1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1),
    }
    logs = {degree: measure_bounds(poly) for degree, poly in polynomials.items()}
    comparisons = [(3, 10, "2.08696"), (6, 8, "1.14110"), (8, 10, "1.18010")]
    for i, j, start in comparisons:
        denominator_lo = j * logs[i][0] - i * logs[j][1]
        denominator_hi = j * logs[i][1] - i * logs[j][0]
        lo, hi = (j-i) / denominator_hi, (j-i) / denominator_lo
        assert Fraction(start) < lo <= hi < Fraction(start) + Fraction(1, 100000)
    # Verify the whole envelopes by comparing each pair of lines at both
    # ends of every rational segment, apart from its own certified crossing.
    def dominates(i, j, c):
        return (1 - c * logs[i][1]) / i > (1 - c * logs[j][0]) / j

    for c in (Fraction(1), Fraction(7, 2)):
        assert dominates(3, 2, c) and dominates(6, 4, c)
    for competitor in (6, 8):
        for c in (Fraction(1), Fraction("2.08697")):
            assert dominates(3, competitor, c)
        for c in (Fraction("2.08696"), Fraction(7, 2)):
            assert dominates(10, competitor, c)
    assert dominates(6, 10, Fraction(1)) and dominates(6, 10, Fraction("1.14111"))
    assert dominates(10, 6, Fraction("1.18010")) and dominates(10, 6, Fraction(7, 2))
    assert (1 - Fraction(7, 2) * logs[10][1]) / 10 > Fraction(1, 56)
    print("Certified the three window crossings and their envelopes through c=3.50.")


if __name__ == "__main__":
    check_polynomials()
    check_frobenius()
    check_crossings()

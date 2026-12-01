"""Finite rational checks in the branching and return-density argument."""
from fractions import Fraction
from itertools import product

LOW = Fraction(1499, 1000)
HIGH = Fraction(1501, 1000)


def verify_seed():
    quinary = [x + 5*y for x, y in product(range(3), repeat=2)]
    septenary = [x + 7*y for x, y in product(range(4), repeat=2)]
    heads = {2*a + 3*b for a in quinary for b in septenary}
    assert heads == set(range(97)) - {1, 95}

    margin = Fraction(1, 20)
    left, right = Fraction(1, 10), Fraction(23, 20)
    drift = (HIGH - Fraction(3, 2))*max(septenary)
    assert right-left > 1
    assert left-drift > margin
    assert right+drift < (1+LOW)/2 - Fraction(1, 100) - margin
    assert 3-right >= 1
    assert (25+49*HIGH)/2 - 3 - left <= 47


def verify_short_lags():
    for lag in range(2, 9):
        p = 5**lag
        q = 49
        while LOW*q < p+14:
            assert max(p-HIGH*q, LOW*q-p) >= 14
            q *= 7
    # log(HIGH/LOW) >= (HIGH-LOW)/HIGH and log(7)<2
    phase_length_lower = (HIGH-LOW)/(2*HIGH)
    bad_tail_upper = Fraction(40, 5**9)
    assert phase_length_lower - bad_tail_upper > Fraction(1, 2000)


if __name__ == "__main__":
    verify_seed()
    verify_short_lags()
    print("Verified the two-choice seed, all short lags, and the density margin.")

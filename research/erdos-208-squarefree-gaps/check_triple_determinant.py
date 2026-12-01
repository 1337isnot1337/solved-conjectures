"""Exact arithmetic checks for the localized modular determinant argument."""

from fractions import Fraction
from math import gcd
from random import Random


def determinant(rows):
    rows = [row[:] for row in rows]
    previous = 1
    sign = 1
    for i in range(len(rows) - 1):
        pivot_row = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot_row is None:
            return 0
        if pivot_row != i:
            rows[i], rows[pivot_row] = rows[pivot_row], rows[i]
            sign = -sign
        pivot = rows[i][i]
        for j in range(i + 1, len(rows)):
            for k in range(i + 1, len(rows)):
                numerator = rows[j][k] * pivot - rows[j][i] * rows[i][k]
                rows[j][k], remainder = divmod(numerator, previous)
                assert remainder == 0
            rows[j][i] = 0
        previous = pivot
    return sign * rows[-1][-1]



def check_higher_degrees():
    rng = Random(40208)
    nonzero = 0
    samples = 0
    for v_degree in (2, 3, 4):
        for max_degree in (2*v_degree, 2*v_degree+3):
            counts = [max_degree-2*(v_degree-j)+1 for j in range(v_degree+1)]
            exponents = [(i, j) for j, count in enumerate(counts) for i in range(count)]
            modulus_power = sum((v_degree-j)*count for j, count in enumerate(counts))
            for _ in range(8):
                p, q = rng.sample((7, 11, 13, 17, 19, 23), 2)
                modulus = (p*q)**2
                center = rng.randrange(100)
                target = rng.choice([b for b in range(1, 60) if gcd(b, modulus) == 1])
                eligible = [x for x in range(90) if gcd(center+x, modulus) == 1]
                rows = []
                for x in rng.sample(eligible, len(exponents)):
                    v = target * pow(center+x, -2, modulus) % modulus
                    v += modulus * rng.randrange(30)
                    rows.append([x**i * v**j for i, j in exponents])
                value = determinant(rows)
                assert value % modulus**modulus_power == 0
                nonzero += int(value != 0)
                samples += 1

    assert nonzero == samples
    # The rational degree ratio 49/9 is within 0.003 of the optimum.
    ratio = Fraction(49, 9)
    threshold = (2*ratio**2-5*ratio+Fraction(10, 3))/(5*ratio**2-13*ratio+10)
    assert threshold == Fraction(2867, 7082)
    limit_below = Fraction(404829, 10**6)
    limit_above = Fraction(404830, 10**6)
    assert 0 < (93*limit_below-25)**2 < 160 < (93*limit_above-25)**2

    v_degree = 10**4
    max_degree = int(ratio*v_degree)
    counts = [max_degree-2*(v_degree-j)+1 for j in range(v_degree+1)]
    p_sum = sum((v_degree-j)*count for j, count in enumerate(counts))
    q_sum = sum(j*count for j, count in enumerate(counts))
    s_sum = sum(count*(count-1)//2 for count in counts)
    assert 0 < p_sum < s_sum and 0 < q_sum < s_sum
    top = Fraction(20241, 50000)
    for i in range(1, 251):
        a = Fraction(2, 5) + (top-Fraction(2, 5))*Fraction(i, 250)
        b = 1-a
        capacity = Fraction(2*a*p_sum-(1-a)*q_sum, s_sum)
        margin = b-3*a/2+capacity/2
        assert margin > 0
        for sigma in (2*b/3, a):
            for gamma in (b/3, a/2):
                width = Fraction(2*sigma*p_sum-(1-2*gamma)*q_sum, s_sum)-margin/4
                assert 0 < width < b/3 and 1-2*gamma < 2*sigma
                assert width*s_sum + (1-2*gamma)*q_sum < 2*sigma*p_sum
                assert sigma + gamma - width/2 < b
    print(f"{samples} nonzero higher-degree minors and 1,000 exponent checks passed")


def main():
    rng = Random(208)
    nonzero = 0
    for degree in (2, 3, 5, 9, 15):
        for _ in range(32):
            p, q = rng.sample((7, 11, 13, 17, 19, 23), 2)
            modulus = (p*q)**2
            start = rng.randrange(100)
            target = rng.choice([b for b in range(1, 60) if gcd(b, modulus) == 1])
            eligible = [x for x in range(70) if gcd(start+x, modulus) == 1]
            rows = []
            for x in rng.sample(eligible, 2*degree):
                v = target * pow(start+x, -2, modulus) % modulus
                v += modulus * rng.randrange(4)
                powers = [x**j for j in range(degree+1)]
                rows.append(powers[:-2] + [v*t for t in powers])
            value = determinant(rows)
            assert value % modulus**(degree-1) == 0
            nonzero += int(value != 0)

    assert nonzero
    for i in range(1, 1001):
        a = Fraction(2, 5) + (Fraction(286, 709) - Fraction(2, 5)) * Fraction(i, 1001)
        b = 1-a
        margin = b - (3*a/2 - (38*a-14)/157)
        eta = margin/4
        assert margin > 0
        for sigma in (2*b/3, a):
            for gamma in (b/3, a/2):
                width = (24*sigma + 28*gamma - 14)/157 - eta
                assert 0 < width < b/3
                assert 157*width + 14*(1-2*gamma) < 12*(2*sigma)
                assert sigma + gamma - width < b
    print(f"160 exact determinant checks ({nonzero} nonzero) and 4,000 exponent checks passed")


if __name__ == "__main__":
    main()
    check_higher_degrees()

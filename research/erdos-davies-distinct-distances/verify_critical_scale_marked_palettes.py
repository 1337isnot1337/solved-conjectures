"""Checks for the atomic model and the joint palette budget."""
from fractions import Fraction as F
from math import isqrt
from random import Random


def sqrt_interval(value, bits=40):
    d = 1 << bits
    lo = isqrt(value.numerator*d*d//value.denominator)
    return F(lo, d), F(lo+1, d)


def main():
    rng = Random(657)
    for _ in range(1000):
        T, a = F(rng.randint(1, 15), 17), rng.randint(-100, 100)
        d = [F(j-a)*T for j in range(a-10, a+11)]
        assert sorted(abs(x)/2 for x in d) == sorted(F(abs(j))*T/2 for j in range(-10, 11))
        assert sorted(x*x/8 for x in d) == sorted(F(j*j)*T*T/8 for j in range(-10, 11))
        n = rng.randint(10,100)
        s = rng.randint(1,n)
        row = set(rng.sample(range(n+s),n))
        left, right = sorted(rng.sample(range(n+s),2))
        assert sum(x not in row for x in range(left)) + sum(
            x not in row for x in range(right,n+s)
        ) <= s
    for b in (F(1,100), F(1,50), F(1,5)):
        blo, bhi = sqrt_interval(b)
        for M in (F(10), F(1000), F(100000)):
            alo, ahi = sqrt_interval(M-b)
            clo, chi = sqrt_interval(M-2*b)
            # Omitting the common factor sqrt(8)/pi, the excess for an
            # exceptional row up to M tends upwards to sqrt(b).
            lo, hi = blo+clo-ahi, bhi+chi-alo
            assert hi > 0 and lo <= bhi
            assert ahi-clo <= b/F(1, 2)/(alo+clo)
    print("Passed 1,000 atomic/budget checks and 9 residual-mass intervals.")


if __name__ == "__main__":
    main()

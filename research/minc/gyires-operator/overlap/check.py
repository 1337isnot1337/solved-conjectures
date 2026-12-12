"""Check the overlap criterion's scalar inequalities with directed integer bounds."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

# 10000 times the heavy trial weight, in order d = 2, ..., 100.
TRIAL = [
    99540, 51699, 45835, 42579, 40503, 39060, 37994, 37173, 36520, 49249,
    48548, 47956, 47449, 47008, 46622, 46281, 45976, 45703, 45456, 45232,
    45027, 44840, 44667, 44508, 44360, 44223, 44095, 43975, 43863, 43757,
    43658, 43565, 43476, 43393, 43313, 43238, 43167, 43098, 43034, 42972,
    42912, 42856, 42801, 42749, 42699, 42651, 42605, 42561, 42518, 42477,
    42437, 42399, 42362, 42326, 42291, 42258, 42225, 42194, 42163, 42134,
    42105, 42077, 42050, 42024, 41999, 41974, 41950, 41926, 41903, 41881,
    41859, 41838, 41817, 41797, 41778, 41758, 41740, 41721, 41703, 41686,
    41669, 41652, 41636, 41620, 41604, 41589, 41574, 41559, 41545, 41531,
    41517, 41503, 41490, 41477, 41464, 41452, 41439, 41427, 41415,
]
SCALE = 10**14


def reduced(a, b):
    """Enclose SCALE log(a/b), assuming 1 <= a/b <= 2."""
    assert b <= a <= 2*b
    # w = (a-b)/(a+b), log(a/b) = 2 sum_{k odd} w^k/k.
    x, y = a-b, a+b
    lo = sum((2*SCALE*x**k)//(k*y**k) for k in range(1, 20, 2))
    # Ten roundings and the tail, bounded by 2*(1/3)^21/(21*(1-1/9)).
    tail = (2*SCALE*9)//(21*8*3**21)+1
    return lo, lo+10+tail


LOG2 = reduced(2, 1)


@lru_cache(None)
def log_range(a, b=1):
    assert a >= b > 0
    j = 0
    while 2*b <= a:
        b *= 2
        j += 1
    low, high = reduced(a, b)
    return low+j*LOG2[0], high+j*LOG2[1]


def row_trials():
    assert len(TRIAL) == 99
    for d, t in enumerate(TRIAL, 2):
        r = 3 if 3 <= d <= 10 else 4
        m = r*(d-1)
        M = m+1
        base = 10000
        assert t >= base
        # Upper bounds on SCALE*M*log(C_H) and SCALE*m*M*log(C_L).
        heavy = sum(log_range(t+base*k, base)[1] for k in range(M))
        heavy -= M*log_range(d*t, base)[0]
        light = m*sum(log_range(k)[1] for k in range(1, M+1))
        light += sum(k*log_range(t+base*k, base*(k+1))[1] for k in range(1, M))
        light -= m*M*log_range(d*r)[0]
        assert d*heavy < (1-d)*SCALE*M, d
        assert d*light < (1-d)*SCALE*m*M, d
    print("Both row tests passed for all 99 trial weights")


def constants():
    for n in (2, 3, 4):
        # With m=1 require 2 - 1/n > n + log(n!/n^n).
        assert (2*n-1-n*n)*SCALE+n*log_range(n**n, factorial(n))[0] > 0
    for z in (F(1, 3), F(4, 5)):
        x = F(25, 4)*z
        assert log_range(x.numerator, x.denominator)[0] > SCALE*2*z
    assert log_range(7)[0] > F("1.9")*SCALE
    assert log_range(7)[1] < 2*SCALE
    assert log_range(49, 44)[0] > SCALE/12
    assert F(44, 10) * F(81, 10) / (5*100) < F(2, 27)
    # The lower bound on d for r=6, using e^9 > 2.7^9.
    assert F(27, 10)**9/35 > 201
    assert 201-1 >= 5*6**2
    print("Lower-bound endpoints and large-parameter constants passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    constants()
    row_trials()

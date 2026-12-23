"""Rational bounds for the coefficient 64 in coefficient.md. Standard Python 3.10+."""
from fractions import Fraction as Q
from math import factorial


def exp_interval(x):
    # Taylor through degree 20 and a geometric upper bound for the positive tail.
    assert 0 < x < 22
    lo = sum(x**i / factorial(i) for i in range(21))
    return lo, lo + x**21 / factorial(21) / (1 - x/22)


def odd_cycles():
    assert all(2**k+1 <= 64*k*k for k in range(1, 14))
    assert exp_interval(Q(1, 3))[1] < Q(7, 5)
    assert exp_interval(Q(1, 6))[1] < Q(6, 5)
    assert Q(2, 5)/(1-Q(2, 5))*Q(6, 5) < Q(5, 6)
    assert exp_interval(Q(1, 2))[1] < Q(5, 3)
    c = Q(1, 2) + (Q(5, 3)-Q(3, 2))/3
    assert c == Q(5, 9) and Q(5, 3)/(1-c) == Q(15, 4)
    e, b = Q(27, 10), Q(83, 10)
    assert exp_interval(Q(1))[0] > e
    assert exp_interval(Q(17, 8))[0] > b
    # Each failure bound decreases from k=14 onward.
    assert Q(15, 14)*2/e < 1 and 2*Q(15, 4)/b < 1
    assert 14*(2**14+1)/e**14 < Q(1, 4)
    assert (2**14+1)*(Q(15, 4)/b)**14 < Q(1, 4)
    assert exp_interval(Q(84, 13))[0] > 400
    # For x=1/(26k), sinh(x)/x <= 1/(1-x^2).
    assert 1/(1-Q(1, 26*14)**2) < Q(1001, 1000)
    cost = Q(1001, 1000)*Q(200, 199)*Q(17, 4)/26
    assert cost < Q(1, 6)
    assert cost == Q(1309, 7960)
    print("All rational bounds passed. Cost at most", cost, "< 1/6")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    odd_cycles()

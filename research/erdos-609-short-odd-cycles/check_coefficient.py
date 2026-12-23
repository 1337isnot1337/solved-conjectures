"""Rational bounds for the refined upper bounds in coefficient.md. Standard Python 3.10+."""
from fractions import Fraction as Q
from math import factorial


def exp_interval(x):
    # Taylor through degree 20 and a geometric upper bound for the positive tail.
    assert 0 < x < 22
    lo = sum(x**i / factorial(i) for i in range(21))
    return lo, lo + x**21 / factorial(21) / (1 - x/22)


def odd_cycles():
    assert all(2**k + 1 <= min(32*k*k, 24*k*k + 104*k) for k in range(1, 13))
    assert 24*13 + 104 == 32*13

    # Centred partial Gram estimate and contraction.
    allowance = Q(617, 2500)
    a = Q(32, 25)
    assert exp_interval(allowance)[1] < a
    assert a*a - 1 == Q(399, 625) < Q(2, 3)
    assert 2*(a*a - 1) - (a - 1) == Q(623, 625)
    assert (2 + Q(1, 500))*(a*a - 1) - (a - 1) < 1

    # Exponential moment on the full box.
    assert exp_interval(Q(1, 2))[1] < Q(5, 3)
    c = Q(1, 2) + (Q(5, 3) - Q(3, 2))/3
    assert c == Q(5, 9) and Q(5, 3)/(1-c) == Q(15, 4)

    # At k=13 and at each subsequent step, N=2**k+1 grows by less than two.
    n = 2**13 + 1
    assert exp_interval(Q(419, 200))[0] > Q(81, 10)
    budget = Q(13, 14)*Q(81, 10)
    assert n*Q(15, 4)**13 < budget**13
    assert 2*Q(15, 4) < budget
    assert exp_interval(Q(32, 17))[0] > Q(131, 20)
    assert 3*(14*n)**2 < Q(131, 20)**13
    assert exp_interval(Q(24, 17))[0] > 4

    # The square of a second signed coordinate absorbs the cross term.
    x = Q(1, 17*13)
    assert (1-x)**2 > Q(9, 10)
    assert Q(9, 10) - Q(1, 9)/Q(9, 10) > Q(2, 3)
    assert Q(2, 3)**2 == 4*Q(1, 9)
    assert 1/(1-x*x) < Q(1001, 1000)
    cost = Q(1001, 1000)*Q(419, 100)/17
    assert cost == Q(419419, 1700000) < allowance
    print("All rational bounds passed. Cost at most", cost, "<", allowance)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    odd_cycles()

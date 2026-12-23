"""Exact arithmetic for the uniform coefficient 24 in coefficient.md. Standard Python 3.10+."""
from fractions import Fraction as Q
from math import factorial


def exp_interval(x):
    # Taylor through degree 20 and a geometric upper bound for the positive tail.
    assert 0 < x < 22
    lo = sum(x**i / factorial(i) for i in range(21))
    return lo, lo + x**21 / factorial(21) / (1 - x/22)


def centre_example():
    # One colour graph at k=12. A long odd cycle and 640 isolated vertices.
    length = 24*12**2 + 1
    isolated = 2**12 + 1 - length
    centres = list(range(0, length - 128, 129))
    gaps = [b-a for a, b in zip(centres, centres[1:] + [length])]
    assert min(gaps) > 128 and max(gaps)//2 <= 128
    assert len(centres)*64 <= length
    assert isolated == 640
    assert len(centres) + 1 == 27 <= 2**(12-6) + 1
    print("Checked cycle length", length, "with", isolated, "isolates and 27 indices")


def odd_cycles():
    assert all(2**k + 1 <= 24*k*k for k in range(1, 12))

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

    # N grows by less than a factor of two at each step.
    n = 2**12 + 1
    assert exp_interval(Q(419, 200))[0] > Q(81, 10)
    budget = Q(13, 14)*Q(81, 10)
    assert n*Q(15, 4)**12 < budget**12
    assert 2*Q(15, 4) < budget

    # With m=2**(k-6)+1 and d=4/2**k, m*d=1/16+4/2**k.
    assert Q(1, 16) + Q(4, 2**12) <= Q(1, 14)
    assert exp_interval(Q(24, 17))[0] > 4
    assert Q(1, 4**12) < Q(1, 1000)
    x = Q(1, 17*12)
    assert 128*x <= Q(2, 3) and exp_interval(Q(2, 3))[1] < 2

    # The near centre controls its own cancellation and every other cross term.
    large = Q(1, 4)
    small = Q(1, 1000)**2 / large
    ratio = Q(10001, 10000)
    assert large-small >= Q(1, 5)
    assert large+small <= ratio*(large-small)
    assert 4*Q(1, 16)**2 < Q(1, 5)**2
    assert 1/(1-x*x) < Q(1001, 1000)
    cost = Q(1001, 1000)*ratio*Q(419, 100)/17
    assert cost == Q(4194609419, 17000000000) < allowance
    print("All rational bounds passed. Cost at most", cost, "<", allowance)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    centre_example()
    odd_cycles()

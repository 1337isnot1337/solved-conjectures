"""Exact bounds for the constants in ENTROPY.md, using only rational arithmetic."""

from fractions import Fraction as Q

M, B, U, P = map(Q, ("5.662", "2.562", "2.570", "0.609"))
A4, A5 = map(Q, ("11.834", "24.172"))


def log_bounds(x):
    # log(x) = 2 atanh((x-1)/(x+1)). Bound the tail by a geometric series.
    x = Q(x)
    if x < 1:
        lo, hi = log_bounds(1/x)
        return -hi, -lo
    w = (x-1)/(x+1)
    terms = 120
    lo = 2*sum(w**(2*j+1)/(2*j+1) for j in range(terms))
    hi = lo + 2*w**(2*terms+1)/((2*terms+1)*(1-w*w))
    return lo, hi


def F(x):
    x = Q(x)
    if x == 1:
        return Q(0), Q(0)
    a, b = log_bounds(x)
    c, d = log_bounds(x-1)
    return x*a-(x-1)*d, x*b-(x-1)*c


def excess(x, y):
    """Bounds for F(x) - F(x-y) - log(2)."""
    a, b = F(x)
    c, d = F(x-y)
    e, f = log_bounds(2)
    return a-d-f, b-c-e


def verify():
    # All powers and logarithm truncation bounds are rational.
    for x, y in ((B, 1), (M, U), (U, U*(1-P)), (A4, M), (A5, A4)):
        assert excess(x, y)[0] > Q("0.00001")
    assert excess(M, B)[0] > -Q("0.00267")
    assert log_bounds((M-B)/(M-B-1))[0] > Q("0.389")
    assert log_bounds((B-1)**2 / (B*(B-2)))[1] < Q("0.528")
    print("five positive gaps, the budget and both derivatives verified")

    assert B/(M-B) * (P - (M-B)/M) > Q("0.050")
    assert (M-1)/(2*M) < Q("0.412")
    assert (M-B-1)/(2*(M-B)) < Q("0.339")
    weight = Q(389, 528)
    upper = (Q("0.339") + Q("0.412")/weight) * Q("0.00267")
    assert upper < Q("0.049")**2 < Q("0.050")**2
    print("upper bound on squared bias:", upper)
    print("strictly below (49/1000)^2, lower bound above (50/1000)^2")

    assert (A5 + Q(1, 2))/32 == Q("0.771")
    print("lower coefficient:", (A5 + Q(1, 2))/32)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions by running without -O.")
    verify()

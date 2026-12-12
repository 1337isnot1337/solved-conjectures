#!/usr/bin/env python3
"""Rational checks for cutoff.md and penalized-partition.md.

Every decimal in a mathematical expression below is converted by q from
its printed decimal representation. There are no floating-point operations
on the resulting bounds. The graph arguments are in the two written proofs.
"""
from fractions import Fraction
from math import comb, factorial


def q(x):
    return Fraction(str(x))


def upper_log(ratio, bound):
    """A finite positive lower sum for exp(bound) already exceeds ratio."""
    assert ratio > 1 and bound > 0
    assert sum(bound**i / factorial(i) for i in range(15)) > ratio
    return bound


def partition():
    delta = q(.028)
    step = q(.001)
    assert 2 * q(2.25) == q(4.5)
    assert q(4.5) * q(.93) - 2 - step >= q(2.18)
    # On 0 <= s < 1/3, (1-s)^2 - .93*(1-3s) has positive
    # linear and quadratic coefficients and constant term .07.
    assert 3 * q(.93) - 2 > 0 and 1 - q(.93) > delta
    assert (1 - q(.83))**2 > delta
    assert 6 * q(.83) > q(4.5)
    assert delta / (q(4.5) * q(.83) - 1) < q(.011)
    assert 1 - q(.011) > q(.93)
    assert 4 * q(1.024) - 2 + step <= q(2.18)


rho = Fraction(1, 40_000_000)  # upper bound, including equality
a = q(.0017)
pad = q(.00171)
g = q(.00000292)
m = q(.009)
V = q(.19)
w = q(.021)
radius = q(.024)
beta_hi, beta_lo = q(.014), -q(.013)
mu = q(.014)
X = q(.021)
cut1, cut2 = q(.059), q(.27)
credit1, credit2 = q(.027), q(.075)
split = q(.195)
loss1, loss2 = q(.086), q(.16)
Q0, Q1, Q2 = q(8.1), 15, 24
M0, M1, M2 = q(.053), q(.081), q(.143)
Om1, Om2 = q(.0065), q(.011)
G1, G2, G49 = q(.0135), q(.0136), q(.020)


def rows():
    assert 1 // a + 1 // m <= 700
    assert a*a + rho <= g < w*w
    assert 2*a*(1-V-rho/2-(2*a+rho)/2) > a
    assert a+rho <= pad
    assert 1/(1-w-pad) - 1 < radius
    assert V + a/(1-w-pad) < split
    for v, T, loss, Q, M, log_bound in [
        (0, w, 0, Q0, M0, q(2.21)),
        (cut1, q(.077), loss1, Q1, M1, q(2)),
        (2*cut1, q(.136), loss2, Q2, M2, q(1.39)),
    ]:
        assert 0 <= v < T <= V
        if T != w:
            assert (T+pad)/(1-T-pad) < loss
        # Upper bound discards the negative integral endpoint contribution.
        correction = upper_log((V-v)/(T-v), log_bound)
        correction += (v+pad)/(T-v)
        correction /= 1-V-pad
        assert 1/(V-v) + correction <= Q
        assert m/(V-v) + a*correction <= M
        assert M*49 <= Q


def err(h):
    return rho*(701+h)**2


def contacts():
    p = 2*Q0/49
    assert p < 1 and 3*p < 1
    assert radius + 49*a <= 1
    # Concave in d for either term in max(d^2,(49a)^2).
    for d in (radius, 1):
        for z in (d*d, (49*a)**2):
            assert (1-p)*(2*d-d*d-err(0)) > p*(z+err(49)) + 2*g*Q0**2
    assert -radius**2 - err(0) >= beta_lo
    C = (radius+49*a)**2 + err(49)
    assert (p*C + 2*g*Q0**2)/(1-p) <= beta_hi
    assert (3*p-1)*beta_lo + 3*p*C + 6*g*Q0**2 <= 2*mu
    for h, G in [(1, G1), (2, G2), (49, G49)]:
        assert (beta_hi + (radius+h*a)**2 + err(h))/2 <= G
    for Q, om in [(Q1, Om1), (Q2, Om2)]:
        assert Q*G49/49 + g*Q**2/2 <= om


def arrivals():
    assert mu/(1-rho) <= q(.015)
    assert mu/(1-rho) + radius <= q(.039)
    assert 2*mu - beta_lo <= 2*X
    # For light rows the worst deficit for the subset test is a.
    limit = q(.05)
    assert limit+rho < 1-rho
    assert limit*(cut1+a-rho/2-(limit+rho)/2) > a
    assert limit/2 + a/(1-w-pad) + rho/2 <= credit1
    # For H rows the slopes give the worst case at z = -radius.
    assert 2*(credit2-q(.015)) > rho
    assert 2*(cut2-credit2) < 1-rho
    assert (2*(credit2+radius)-rho)*(cut2-credit2-rho/2) > mu+radius
    assert cut1-credit1 < split == cut2-credit2
    assert rho <= cut1-credit1


def extension():
    # These bounds hold throughout [lo,hi], including intervals containing
    # a change of which affine expression attains a maximum.
    bound = q(0)
    for b in range(195, 1015):
        lo, hi = Fraction(b, 1000), Fraction(b+1, 1000)
        d1 = lo-loss1
        d2 = max(lo, 1-q(.039)-credit2-hi)-loss1
        f = max(w, 1-a-credit1-hi)
        assert 0 < d1 <= d2 and f > 0
        cost = (X+Om1)/(d1*d2) + ((G1+g*Q1)/f + M1*hi)/d1
        bound = max(bound, cost)
    assert bound < q(.88)
    d = 1-q(.039)-2*cut2-loss2
    f = 1-a-2*(split+credit1)
    assert d == q(.261) and f == q(.5543)
    cost = (X+Om2)/d**2 + ((G2+2*g*Q2)/f + M2*2*split)/d + comb(2, 2)*g/f**2
    assert cost < q(.78)
    print("One-point bound on all 820 closed intervals < 0.88")
    print("Two-point bound < 0.78")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked")
    partition()
    rows()
    contacts()
    arrivals()
    extension()
    print("All rational comparisons passed for r >= 40,000,000")

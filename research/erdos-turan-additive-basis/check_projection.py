"""Exact scalar checks for the three-projection sixth-moment bound."""
from fractions import Fraction as Q
from math import comb, factorial


def product(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def check_envelope():
    # Taylor lower bound for the exponential in the proof of (12).
    n = 9
    poly = [Q(7, 4)**i/factorial(i) for i in range(n+1)]
    for factor, base in [(8, [Q(1, 9), Q(-5, 3), 1]), (Q(8, 3), [Q(-1, 3), 1])]:
        for i, coeff in enumerate(product(base, base)):
            poly[i] -= factor*coeff
    for a in range(6):
        # Coefficients in ascending powers of u-a.
        coeffs = [sum(poly[j]*comb(j, i)*a**(j-i) for j in range(i, n+1))
                  for i in range(n+1)]
        if a < 5:
            # Bernstein coefficients on [a,a+1].
            coeffs = [sum(coeffs[i]*Q(comb(k, i), comb(n, i)) for i in range(k+1))
                      for k in range(n+1)]
        assert min(coeffs) > 0


def check():
    rows = [[1], [1, -1], [1, -2, Q(1, 2)]]
    for i, row in enumerate(rows):
        for j, other in enumerate(rows):
            assert sum(factorial(k)*v for k, v in enumerate(product(row, other))) == (i == j)
    alpha = Q(1, 3)
    gamma = [Q(1)]
    for j in range(4):
        gamma.append(gamma[-1]*(2*alpha+j))
    values = []
    for v in [Q(0), Q(1, 4)]:
        base = [alpha**2, -alpha, v]
        values.append(sum(t*m for t, m in zip(product(base, base), gamma)))
    assert max(values) == Q(1, 3)
    assert max(values) - (alpha/2)**2 == Q(11, 36)
    assert 2*(max(values) - alpha**2) == Q(4, 9)
    assert 16 + 8100*Q(11, 36) == 2491
    assert 8100*Q(4, 9) == 3600 and 2491 - 1800 == 691
    assert 2*691**2 > 64*2491
    kappa, loss = Q("4.37"), Q("4.35")
    assert 4 + Q(512, 1382) > kappa
    assert Q(512*16200, 1382**2) < loss
    assert 36 + 6*kappa == Q("62.22") < 64
    assert Q(9, 4)*6 > 2*loss
    p = (24-kappa)/2
    gap = 108-p*p
    assert gap == Q("11.665775") > 108*Q("0.108")
    threshold = 125*p/64
    assert threshold > 12 and threshold**2 - 24*threshold + 108 > gap
    check_envelope()

    r = Q(4, 5)
    assert kappa*(1+2*r) >= 8
    bracket = [p*x for x in product([1, 1, 1], [1, 1, 1])]
    bracket[0] -= 2*kappa
    bracket[1] -= kappa
    assert min(bracket) > 0
    bracket = [r*x for x in bracket]
    bracket[0] += 8-loss
    poly = product([1, -2, 1], bracket)
    poly[0] -= loss
    poly[4] += 9*r*p/4
    assert poly == list(map(Q, ["0.16", "3.188", "3.65", "-19.2", "17.667", "0", "7.852"]))
    assert poly[6] >= poly[1] > 0
    assert 4*poly[2]*poly[4] > (poly[3]+poly[1])**2
    print("kappa =", kappa, "total =", 36 + 6*kappa, "tail =", gap)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check()

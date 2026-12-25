"""Exact scalar checks for the third-order additive energy argument."""
from fractions import Fraction as Q

alpha = Q(1, 3)
theta = Q(147, 250)
b = alpha/2 + (theta-alpha)**2
mom = [Q(1)]
for j in range(4):
    mom.append(mom[-1] * (2*alpha+j))


def split_bound(v):
    # E (v U^2 - theta U + theta^2)^2 for U of shape 2/3.
    poly = [theta**2, -theta, v]
    return sum(x*y*mom[i+j] for i, x in enumerate(poly)
               for j, y in enumerate(poly))


def check():
    jmax = max(map(split_bound, [Q(0), Q(1, 4)]))
    assert jmax - b*b < Q(1791, 10000)
    y = Q(87, 2000)
    assert Q(1791, 10000)*y < (alpha*(Q(4, 15)-y/30))**2
    kappa = 4*(1+y)
    assert kappa == Q(2087, 500)
    assert 5*kappa < 24
    gap = 108 - (24-kappa)**2/4
    assert gap > Q(973, 100) > 108*Q(9, 100)
    assert 36 + 6*kappa == Q(61044, 1000)
    print("J =", jmax, "J-b^2 =", jmax-b*b, "kappa =", kappa, "tail =", gap)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check()

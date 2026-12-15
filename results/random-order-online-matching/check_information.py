"""Rational checks for the degree-256 and information extension."""

from fractions import Fraction as Q
from math import factorial

from certificate import H, W, log_upper, require


def main():
    p = Q(H, W)
    c = Q(1, 25)
    cuts = [Q(d, 1000) for d in (3, 4, 8, 16, 30)]
    alpha = Q(93, 10)
    require(p * (1 - (1-cuts[0])**256) >= alpha*cuts[0])
    require(sum(alpha**i/factorial(i) for i in range(21)) > 10000)
    for a, b in zip(cuts, cuts[1:]):
        low = 1-b/c-(b/c)*log_upper(c/b)
        require(p*(1-a)**256 <= c*low)
    require(p*(1-cuts[-1])**256 < Q(3, 100000))
    require(Q(81680389742114, 10**14)/Q(9999, 10000) < Q(8169, 10000))
    print("Degree 256: six intervals and final ratio passed.")


if __name__ == "__main__":
    main()

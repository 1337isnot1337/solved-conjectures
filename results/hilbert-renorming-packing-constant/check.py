"""Exact check of the two inequalities used for n = 400 in PROOF.md, Section 2.

With nu = 200 and q = 423/2:
  (A) J_nu(q) < 0, so the first positive zero j of J_nu satisfies j < q;
  (B) q^400 * 2^200 < (200!)^2 * 4^400, so Levenshtein's bound gives
      delta_400 < 2^(-200) and gamma(l_2^400) > sqrt(2).
Only rational arithmetic is used.
"""
from fractions import Fraction
from math import factorial


def bessel_sign(nu, q):
    """Sign of J_nu(q), q > 0 rational.

    J_nu(q) is a positive factor times sum_k (-1)^k w^k / (k! (nu+1)...(nu+k)), w = (q/2)^2.
    Once the terms decrease, the alternating tail is at most the next term.
    """
    w = (q / 2) ** 2
    term, total, k = Fraction(1), Fraction(1), 0
    while True:
        k += 1
        term *= w / (k * (nu + k))
        total += -term if k % 2 else term
        following = term * w / ((k + 1) * (nu + k + 1))
        if w < (k + 1) * (nu + k + 1) and abs(total) > following:
            return 1 if total > 0 else -1


def density_inequality(n, q):
    h = n // 2
    return q**n * 2**h < factorial(h) ** 2 * 4**n


def require(condition, message):
    if not condition:
        raise SystemExit("FAILED: " + message)
    print("ok:", message)


if __name__ == "__main__":
    q = Fraction(423, 2)
    require(bessel_sign(200, q) < 0, "J_200(423/2) < 0")
    require(density_inequality(400, q), "(423/2)^400 * 2^200 < (200!)^2 * 4^400")
    # Controls: the same tests must be able to fail.
    require(bessel_sign(200, Fraction(200)) > 0, "control: J_200(200) > 0")
    require(not density_inequality(400, Fraction(212)), "control: the inequality fails for 212")
    require(bessel_sign(50, Fraction(57)) > 0, "control: J_50(57) > 0")
    require(not density_inequality(100, Fraction(57)), "control: the inequality fails for n = 100 and 57")

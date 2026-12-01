"""Check the combined CRT and local curve determinant for Erdős 208."""

from fractions import Fraction
from math import comb, prod

from check_triple_determinant import determinant


def monomials(x, v, counts):
    return [x**i * v**j for j, count in enumerate(counts) for i in range(count)]


def check_minors():
    minor_count = lift_count = 0
    for counts in ((11, 13), (14, 16, 18)):
        n = sum(counts)
        p_exp = sum((len(counts)-1-j)*count for j, count in enumerate(counts))
        for p, q, local_prime in ((3, 5, 2), (3, 7, 5), (5, 7, 3)):
            modulus = (p*q)**2
            residue = p+q
            center = 2*modulus
            degree = max(counts)+2
            points = []
            for row in range(n):
                # All x share a local residue, and v is an integer polynomial in x.
                x = 1 + row*modulus*local_prime
                r = center+x
                v = residue+r**degree-1
                assert (r*r*v-residue) % modulus == 0
                points.append((x, r, v))
            value = determinant([monomials(x, v, counts) for x, _, v in points])
            assert value
            assert value % (modulus**p_exp * local_prime**comb(n, 2)) == 0
            minor_count += 1

            if len(counts) == 2:
                location = -center
                fixed = [
                    [modulus*location**i for i in range(13)]
                    + [-residue*location**i for i in range(13)],
                    [0] + [modulus*i*location**(i-1) for i in range(1, 13)]
                    + [0] + [-residue*i*location**(i-1) for i in range(1, 13)],
                ]
                actual = [monomials(x, (r*r*v-residue)//modulus, (13, 13))
                          for x, r, v in points]
                augmented = determinant(fixed+actual)
                assert abs(augmented) * modulus**11 == abs(value) * prod(
                    r*r for _, r, _ in points
                )
                lift_count += 1
    print(f"{minor_count} nonzero combined minors and {lift_count} lift identities passed")


def check_exponents():
    a_top = Fraction(4071, 10000)
    i_limit, j_limit, k_limit = Fraction(37, 18), Fraction(43, 18), Fraction(1627, 162)
    slack = Fraction(1, 100000)
    dwidth_dsigma = 2*i_limit/k_limit
    dwidth_dgamma = 2*j_limit/k_limit
    for s_weight, q_weight, p_weight, count in ((133, 13, 11, 24), (364, 52, 44, 48)):
        pairs = comb(count, 2)
        assert 1 - (1-Fraction(s_weight, pairs))*dwidth_dsigma - Fraction(2*p_weight, pairs) > 0
        assert 1 - (1-Fraction(s_weight, pairs))*dwidth_dgamma - Fraction(2*q_weight, pairs) > 0
    assert 1 - 3*dwidth_dsigma/4 > 0 and 1 - 3*dwidth_dgamma/4 > 0

    checked = 0
    for step in range(251):
        a = Fraction(2, 5) + (a_top-Fraction(2, 5))*Fraction(step, 250)
        b = 1-a
        for sigma in (2*b/3, a):
            for gamma in (b/3, a/2):
                kappa, nu = 2*sigma, 1-2*gamma
                width = (kappa*i_limit-nu*j_limit)/k_limit-slack
                eta2 = (133*width+13*nu-11*kappa)/276+slack
                eta3 = (364*width+52*nu-44*kappa)/1128+slack
                assert 0 < min(eta2, eta3) <= max(eta2, eta3) < width < b/3
                assert sigma+gamma-min(width-eta2, width-eta3, 3*width/4) < b
                checked += 1
    print(f"{checked:,} exact prime-box exponent checks passed")


if __name__ == "__main__":
    check_minors()
    check_exponents()

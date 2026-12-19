"""Exact constants and small-set checks for LINEAR-ERRORS and SPLIT-SYMMETRY.

No external dependencies. These checks do not search for general hypergraphs.
"""

from fractions import Fraction as Q
from itertools import combinations, product


def check_constants():
    # Use the largest z. All errors tested below are bounded by
    # nonnegative multiples of z, and 1/t is bounded by z/3.
    z = Q(1, 10**8)
    u, a = 230 * z, Q(1, 4) - 2 * z / 3
    eta = 350 * u
    gamma = 43 * u + 6 * eta
    small = Q(1, 10000)
    retained = Q(98, 100)
    assert 0 < u <= small
    assert (3 + z + small) / (1 - small) <= Q("3.01")
    # Coefficients of the three deficit and variance terms in (6).
    # For the i-row use functions at (i,j) and (i,k).
    for k in range(6):
        d0, d1, d2, v0, v1, v2 = [int(k == i) for i in range(6)]
        b01 = d0 + d1 + Q(v0 + v1, 2)
        b02 = d0 + d2 + Q(v0 + v2, 2)
        b12 = d1 + d2 + Q(v1 + v2, 2)
        assert 3*b01 + 3*b02 + 2*b12 - 2*d0 - d1 - d2 == (
            4*(d0 + d1 + d2) + 3*v0 + Q(5, 2)*(v1 + v2)
        )
    for x in (Q(0), z):  # Endpoints of the affine bound for sum x_i.
        w = z - x
        assert 4*(3*w + 2*x) + 4*w + 3*(Q("3.03")*z + Q("4.01")*x) <= 30*z
    assert z + 30*z + Q("5.02")*z <= 37*z
    assert z + 2*30*z + 37*z == 98*z
    assert 6*37*z < (1-retained)**2 and 30*z/retained <= 31*z
    assert 98 + 31 == 129 and 2*98 + 31 == 227
    assert 228*z <= u and 98*z + u + 129*z <= 2*u
    assert 3*z + 2*u + Q("4.02")*u <= Q("6.1")*u
    assert Q("10.1")*u + 389*z <= 12*u
    assert z + u + 12*u + z + Q("4.01")*u <= 18*u
    assert z + 2*12*u + 18*u <= 43*u
    assert 6*18*u <= (1-retained)**2
    assert 7*43*u + 2*z + 24*u/retained + 18*u/retained**2 <= eta
    assert a > 170*eta
    # Geometric lemma, sizes of U11, V11, V12 and three losses.
    assert 2*(3*12 + 3 + 21 + 21) == 162
    assert 196*z + 24*u + 12*eta + 3*(18*u + 12*eta) <= 79*u + 48*eta
    assert Q(3,4) + 4*u + (79*u + 48*eta)/3 < 1
    assert gamma < a
    excess = Q("4.5") + Q("2.5")*a - 3*gamma - 83*u - 48*eta - (5 + z)
    assert excess > Q("0.07")
    return excess


def subsets(base, k):
    return [frozenset(t) for t in combinations(base, k)]


def compare_splits():
    # t=6, at=2. Permutations inside the three units let us fix I,J,N.
    X, Y, Z = (frozenset(range(i, i+6)) for i in (0, 6, 12))
    I, J, N = (subsets(unit, 2)[0] for unit in (X, Y, Z))
    count = 0
    for dy, dz in product(range(4), repeat=2):
        for DY, DZ, e in product(subsets(Y, dy), subsets(Z, dz), range(min(dy, dz)+1)):
            EY = frozenset(range(18, 18+dy))
            EZ = frozenset(range(18+dy-e, 18+dy-e+dz))
            LY, LZ = (Y - DY) | EY, (Z - DZ) | EZ
            y1, y2 = (X-I) | N | LY, I | (Z-N) | LY
            z1, z2 = (X-I) | J | LZ, I | (Y-J) | LZ
            j, n = len(J & DY), len(N & DZ)
            assert len(z1 & y2) == 6 - j - dz + n + e
            assert len(z2 & y1) == 6 - n - dy + j + e
            error = max(0, 6-len(z1 & y2), 6-len(z2 & y1))
            assert abs(j-n) <= error and abs(dy-dz) <= 2*error
            count += 1
    return count


def check_padding():
    # Check the extension used in (3) even with one unit of integer error.
    # Enumerate V=U_i2 and W, and every possible size of the initial T.
    count = 0
    for n in range(6, 11):
        size = n//3
        Z = frozenset(range(n))
        options = [v for k in range(size+2) for v in subsets(Z, k)]
        for V, W in product(options, repeat=2):
            for m in range(size+1):
                available = n - len(V | W)
                for overlap in range(m+1):
                    if m-overlap > available or overlap > len(W-V):
                        continue
                    good = available - (m-overlap)
                    need = max(0, size-m-good)
                    assert need <= 2
                    assert need <= len(W-V)-overlap
                    count += 1
    return count


if __name__ == "__main__":
    print("Lower bound for final margin", check_constants())
    print("Complementary split comparisons", compare_splits())
    print("Padding configurations", check_padding())

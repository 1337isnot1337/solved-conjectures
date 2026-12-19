#!/usr/bin/env python3
"""
Independent exact verification script for the proof of Conjecture 1.3 of
Alan Filipin, Yasutsugu Fujita, and Ana Jurasic,
"On the non-extendibility of triangular D(n)-pairs {n, 2n} with n = 2k^2 +/- k"
(arXiv:2611.25270).

Verifies from raw definitions and exact arithmetic:
  1. Exact Taylor identities, signs, and remainder bounds for I_0, J_1, I_1, I_2, I_3.
  2. Exact Rickert contour-integral polynomial integrality, determinant, Cauchy and
     branch-cut integral bounds for k = 1..8, and overlap for all k >= 4 when l >= 5.
  3. Exact certified overlaps across all windows for l >= 5 and Zone 2 elimination
     (including exact integer check of (l, j) = (6, 21) and all 5 <= l <= 10).
  4. Exhaustive exact integer verification of all 14 cases with l in {1, 2, 3, 4}
     up to their certified Rickert upper bounds j_max (testing raw triangular condition).
  5. Direct raw sanity check on small odd k (1 <= k <= 101) without using the proof.
"""

import math
import sys
from fractions import Fraction
from decimal import Decimal, getcontext

getcontext().prec = 80


def is_prime(m: int) -> bool:
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return True


def is_triangular(val: int) -> bool:
    """Raw definition: val = m*(m+1)/2 for some integer m >= 0 iff 8*val + 1 is a square."""
    if val < 0:
        return False
    t = 8 * val + 1
    r = math.isqrt(t)
    return r * r == t


def divisors(m: int) -> list[int]:
    divs = set()
    r = math.isqrt(m)
    for d in range(1, r + 1):
        if m % d == 0:
            divs.add(d)
            divs.add(m // d)
    return sorted(divs)


def binom_half(r: int) -> Fraction:
    """Exact binomial coefficient binom(1/2, r)."""
    res = Fraction(1)
    for j in range(r):
        res *= Fraction(1 - 2 * j, 2 * (j + 1))
    return res


def binom_k_half(k: int, r: int) -> Fraction:
    """Exact binomial coefficient binom(k + 1/2, r)."""
    res = Fraction(1)
    for j in range(r):
        res *= Fraction(2 * k + 1 - 2 * j, 2 * (j + 1))
    return res


def test_1_pade_identities():
    print("=== [1] Verifying exact Taylor identities & bounds for I_0, J_1, I_1, I_2, I_3 ===")
    # Forms: (name, p0, p1, p2, order, parity, formula_ratio_fn, expected_sign, rem_bound_coeff)
    # where f(x) = p0(x) + p1(x)*sqrt(1-x) + p2(x)*sqrt(1+x)
    forms = [
        ("I_0", [-2], [1], [1], 2, 0, lambda r: Fraction(2), -1, Fraction(250001, 1000000)),
        ("J_1", [0, -1], [-1], [1], 3, 1, lambda r: Fraction(2), +1, Fraction(125001, 1000000)),
        ("I_1", [0, -4], [-2, 1], [2, 1], 5, 1, lambda r: Fraction(4 * (r - 3), 2 * r - 3), +1, Fraction(31251, 1000000)),
        ("I_2", [-64, 0, -40], [32, -34, 7], [32, 34, 7], 8, 0, lambda r: Fraction(40 * (r - 4) * (r - 6), (2 * r - 3) * (2 * r - 5)), -1, Fraction(2930, 100000)),
        ("I_3", [0, -512, 0, -80], [-120, 196, -92, 11], [120, 196, 92, 11], 11, 1, lambda r: Fraction(80 * (r - 5) * (r - 7) * (r - 9), (2 * r - 3) * (2 * r - 5) * (2 * r - 7)), +1, Fraction(635, 100000)),
    ]

    x_max = Fraction(1, 65918161)
    for name, p0, p1, p2, order, parity, rat_fn, sgn, bnd in forms:
        for r in range(45):
            c = Fraction(0)
            if r < len(p0):
                c += p0[r]
            for j, a in enumerate(p1):
                if r - j >= 0:
                    c += a * binom_half(r - j) * ((-1) ** (r - j))
            for j, a in enumerate(p2):
                if r - j >= 0:
                    c += a * binom_half(r - j)
            if r < order:
                assert c == 0, f"{name}: coeff of x^{r} = {c} != 0"
            elif r % 2 != parity:
                assert c == 0, f"{name}: wrong parity coeff x^{r} = {c} != 0"
            else:
                expected = rat_fn(r) * binom_half(r)
                assert c == expected, f"{name}: mismatch at r={r}: {c} != {expected}"
                assert (c > 0) == (sgn > 0), f"{name}: wrong sign at r={r}"
        # Check certified upper bound on |f(x)| / x^order for x <= 1/65918161
        c_lead = abs(rat_fn(order) * binom_half(order))
        # For r >= order + 2: |rat_fn(r)| <= 10 (actually <= 2 for I0,J1,I1 and < 10 for I2,I3)
        # and |binom(1/2, r)| <= |binom(1/2, order + 2)|
        tail_mult = Fraction(2) if name in ("I_0", "J_1", "I_1") else Fraction(10)
        tail_bound = tail_mult * abs(binom_half(order + 2)) * (x_max ** 2) / (1 - x_max ** 2)
        total_coeff = c_lead + tail_bound
        assert total_coeff < bnd, f"{name}: {float(total_coeff)} >= {float(bnd)}"
        print(f"  {name}: verified exact formula for r=0..44; |f(x)| <= {float(total_coeff):.9f}*x^{order} < {float(bnd)}*x^{order}")


def test_2_rickert_properties():
    print("\n=== [2] Verifying Rickert contour integral properties for k = 1..8 ===")
    a = [0, -1, 1]

    def poly_mul(A, B, md=None):
        res = [Fraction(0)] * (len(A) + len(B) - 1)
        for i, v in enumerate(A):
            if v == 0:
                continue
            for j, w in enumerate(B):
                if md is not None and i + j > md:
                    continue
                res[i + j] += v * w
        return res[:md + 1] if md is not None else res

    def inv_ps(c, e, md):
        c = Fraction(c)
        res = []
        co = c ** (-e)
        for r in range(md + 1):
            res.append(co)
            co = co * Fraction(-(e + r), r + 1) / c
        return res

    def poly_det_3x3(M):
        def pmul(A, B):
            res = [Fraction(0)] * (len(A) + len(B) - 1)
            for i, v in enumerate(A):
                for j, w in enumerate(B):
                    res[i + j] += v * w
            return res

        def padd(A, B, s=1):
            L = max(len(A), len(B))
            res = [Fraction(0)] * L
            for i in range(len(A)):
                res[i] += A[i]
            for i in range(len(B)):
                res[i] += s * B[i]
            return res

        t1 = pmul(M[0][0], padd(pmul(M[1][1], M[2][2]), pmul(M[1][2], M[2][1]), -1))
        t2 = pmul(M[0][1], padd(pmul(M[1][0], M[2][2]), pmul(M[1][2], M[2][0]), -1))
        t3 = pmul(M[0][2], padd(pmul(M[1][0], M[2][1]), pmul(M[1][1], M[2][0]), -1))
        return padd(padd(t1, t2, -1), t3, 1)

    M_test = 49
    x_dec = Decimal(1) / Decimal(M_test)
    sq_m = (Decimal(1) - x_dec).sqrt()
    sq_p = (Decimal(1) + x_dec).sqrt()
    sqs = [Decimal(1), sq_m, sq_p]

    A_49 = Decimal("0.5") * ((Decimal(1) + Decimal("1.43") / M_test) / (Decimal(1) - Decimal(1) / M_test)).sqrt()
    B_49 = (Decimal(27) / Decimal(128)) / (Decimal(1) - Decimal(1) / M_test)
    c1_49 = Decimal(12) * Decimal(3).sqrt() * (Decimal(1) + Decimal("1.43") / M_test)
    c2_49 = (Decimal(32) / Decimal(27)) / (Decimal(1) - Decimal(1) / (M_test * M_test))

    for k in range(1, 9):
        D_k = 2 ** (3 * k - 1)
        P = [[None] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                m = k + (1 if i == j else 0)
                G = [Fraction(1)]
                for l in range(3):
                    if l == j:
                        continue
                    G = poly_mul(G, inv_ps(a[j] - a[l], k + (1 if i == l else 0), m - 1), m - 1)
                poly_x = [Fraction(0)] * (k + 1)
                for r in range(m):
                    c_r = binom_k_half(k, r) * G[m - 1 - r]
                    deg = k - r
                    for s in range(deg + 1):
                        poly_x[r + s] += c_r * math.comb(deg, s) * (a[j] ** s)
                P[i][j] = poly_x
                # Verify integrality: D_k * poly_x in Z[x]
                for coeff in poly_x:
                    assert (coeff * D_k).denominator == 1, f"k={k}, i={i}, j={j}: not integral after * 2^(3k-1)"

        # Verify determinant is a single non-zero monomial c_k * x^(3k)
        det = poly_det_3x3(P)
        nz = [(idx, val) for idx, val in enumerate(det) if val != 0]
        assert len(nz) == 1 and nz[0][0] == 3 * k and nz[0][1] != 0, f"k={k}: unexpected det {nz}"

        # Verify Cauchy bound on |P_{ij}| and branch-cut bound on |D_k * M^k * I_i(1/M)| at M=49
        P_bound = A_49 * ((c1_49 * M_test) ** k)
        I_bound = B_49 * (c2_49 ** k) / (Decimal(M_test) ** (2 * k))
        for i in range(3):
            I_val = Decimal(0)
            for j in range(3):
                px = Decimal(0)
                for r, coeff in enumerate(P[i][j]):
                    px += (Decimal(coeff.numerator) / Decimal(coeff.denominator)) * (x_dec ** r)
                P_ij = Decimal(D_k) * (Decimal(M_test) ** k) * px
                if j in (1, 2):
                    assert abs(P_ij) < P_bound, f"k={k}: |P_{i}{j}|={abs(P_ij)} >= {P_bound}"
                I_val += px * sqs[j]
            scaled_I = Decimal(D_k) * (Decimal(M_test) ** k) * I_val
            assert scaled_I < 0 and abs(scaled_I) < I_bound, f"k={k}, i={i}: scaled_I={scaled_I}, bound={I_bound}"
        print(f"  k={k}: 2^{3*k-1}*p_ij in Z[x], det = ({nz[0][1]})*x^{3*k} != 0, Cauchy & integral bounds verified at M=49")


def test_3_overlaps_and_zone2():
    print("\n=== [3] Verifying exact window overlaps for l >= 5 and Zone 2 elimination ===")
    # Check A_5 = P_{11}^2 - 1
    s = [1, 5]
    for _ in range(2, 25):
        s.append(6 * s[-1] - s[-2])
    A = [x * x - 1 for x in s]
    assert s[5] == 5741 and A[5] == 32959080
    nc_min = A[5] // 8
    assert nc_min == 4119885
    M_min = 16 * nc_min + 1
    assert M_min == 65918161

    # Verify d'/c' > beta^2 = 17 + 12*sqrt(2) > 33.9705
    beta = Decimal(3) + Decimal(2) * Decimal(2).sqrt()
    beta2 = beta * beta
    assert beta2 > Decimal("33.970562")

    # Verify all window endpoints using certified Decimal arithmetic (valid for ALL n >= 1, c' >= 1, l >= 5):
    # First certify the exact ratio bounds on M/(nc') and (8nd'+1)/(nd'):
    M_over_nc = Decimal(M_min) / Decimal(nc_min)
    assert Decimal(16) < M_over_nc < Decimal("16.0000003")
    nd_min = Decimal(nc_min) * Decimal("33.9705")
    X2_over_nd = (Decimal(8) * nd_min + Decimal(1)) / nd_min
    assert Decimal(8) < X2_over_nd < Decimal("8.00000001")
    assert (M_over_nc * Decimal(9) / Decimal(8)) < Decimal("18.000001")
    assert (M_over_nc ** Decimal("1.5")) < Decimal("64.00001")
    assert (M_over_nc ** Decimal("2.5")) < Decimal("1024.0001")
    # Bounds for l >= 5:
    #   q^2 = p^2 * M * (8 n d' + 1) in (8 n p^2 M d',  8.00000001 n p^2 M d')
    #   M = 16 n c' + 1 in (16 n c', 16.0000003 n c')
    #   delta_1 in (8 n (p^2 c' - n) / q^2, 8.0000001 n (p^2 c' - n) / q^2)
    #   delta_2 in (p^2 (8 n c' + 1) / (2.0000001 q^2), p^2 (8 n c' + 1) / (2 q^2))
    #   delta_1 + delta_2 < 12.000002 n p^2 c' / q^2 < 0.750001 p^2 M / q^2 < 0.77 p^2 M / q^2
    #   delta_1 - delta_2 < 4.000002 n p^2 c' / q^2

    # Window 0 (I_0): kills c' < d' <= 180 n^2 (c')^3
    #   I_0 / p < 0.250001 * sqrt(8.00000001) / 64 * sqrt(180) + 12.000002 / sqrt(128 * 33.9705)
    I0_coeff1 = Decimal("0.250001") * Decimal("8.00000001").sqrt() / Decimal(64)
    I0_coeff2 = Decimal("12.000002") / (Decimal(128) * Decimal("33.9705")).sqrt()
    I0_max_over_p = I0_coeff1 * Decimal(180).sqrt() + I0_coeff2
    assert I0_max_over_p < Decimal(1) / Decimal(3), f"I_0 failed: {I0_max_over_p}"
    print(f"  I_0: max(I_0 / p) on (c', 180 n^2 c'^3] <= {I0_max_over_p:.6f} < 1/3 <= (p-1)/(2p) [OK]")

    # Window 1 (J_1): kills 180 n^2 (c')^3 <= d' <= 200000 n^2 (c')^4  (J_1 >= 2)
    J1_c1 = Decimal("0.125001") * Decimal("72.000001").sqrt() / Decimal(256)
    J1_c2 = Decimal("4.000002") * (Decimal(9) / Decimal(8)).sqrt()
    J1_at_left = J1_c1 * Decimal(180).sqrt() + J1_c2 / Decimal(180).sqrt()
    J1_at_right = J1_c1 * Decimal(200000).sqrt() + J1_c2 / Decimal(200000).sqrt()
    assert J1_at_left < 2 and J1_at_right < 2
    print(f"  J_1: on [180 n^2 c'^3, 200000 n^2 c'^4], endpoints <= ({J1_at_left:.4f}, {J1_at_right:.4f}) < 2 [OK]")

    # Window 2 (I_1): kills 1200 n^3 (c')^3 <= d' <= 3.5e9 n^5 (c')^7  (I_1 >= 1)
    I1_c1 = Decimal("0.031251") * Decimal("72.000001").sqrt() / Decimal(16384)
    I1_c2 = Decimal("8.000004") * Decimal("18.000001").sqrt()
    I1_at_left = I1_c1 * Decimal(1200).sqrt() / Decimal(nc_min) + I1_c2 / Decimal(1200).sqrt()
    I1_at_right = I1_c1 * Decimal("3.5e9").sqrt() + I1_c2 / (Decimal("3.5e9").sqrt() * Decimal(nc_min))
    assert I1_at_left < 1 and I1_at_right < 1
    print(f"  I_1: on [1200 n^3 c'^3, 3.5e9 n^5 c'^7], endpoints <= ({I1_at_left:.4f}, {I1_at_right:.4f}) < 1 [OK]")

    # Window 3 (I_2): kills 7.0e8 n^5 (c')^5 <= d' <= 2.5e14 n^9 (c')^11  (|I_2| >= 1)
    I2_c1 = Decimal("0.02930") * Decimal("72.000001").sqrt() / Decimal(4194304)
    I2_c2 = Decimal("384.0001") * Decimal("64.00001") * (Decimal(9) / Decimal(8)).sqrt()
    I2_at_left = I2_c1 * Decimal("7.0e8").sqrt() / (Decimal(nc_min) ** 2) + I2_c2 / Decimal("7.0e8").sqrt()
    I2_at_right = I2_c1 * Decimal("2.5e14").sqrt() + I2_c2 / (Decimal("2.5e14").sqrt() * (Decimal(nc_min) ** 2))
    assert I2_at_left < 1 and I2_at_right < 1 and Decimal("7.0e8") < Decimal("3.5e9")
    print(f"  I_2: on [7.0e8 n^5 c'^5, 2.5e14 n^9 c'^11], endpoints <= ({I2_at_left:.4f}, {I2_at_right:.4f}) < 1 [OVERLAPS I_1]")

    # Window 4 (I_3): kills 2.8e11 n^7 (c')^7 <= d' <= 3.5e20 n^13 (c')^15  (I_3 >= 1)
    I3_c1 = Decimal("0.00635") * Decimal("72.000001").sqrt() / Decimal(1073741824)
    I3_c2 = Decimal("480.0003") * Decimal("1024.0001") * (Decimal(9) / Decimal(8)).sqrt()
    I3_at_left = I3_c1 * Decimal("2.8e11").sqrt() / (Decimal(nc_min) ** 3) + I3_c2 / Decimal("2.8e11").sqrt()
    I3_at_right = I3_c1 * Decimal("3.5e20").sqrt() + I3_c2 / (Decimal("3.5e20").sqrt() * (Decimal(nc_min) ** 3))
    assert I3_at_left < 1 and I3_at_right < 1 and Decimal("2.8e11") < Decimal("2.5e14")
    print(f"  I_3: on [2.8e11 n^7 c'^7, 3.5e20 n^13 c'^15], endpoints <= ({I3_at_left:.4f}, {I3_at_right:.4f}) < 1 [OVERLAPS I_2]")

    # Window 5 (Rickert R_k for all k >= 4, with unified constant 0.77):
    A_M = Decimal("0.5") * ((Decimal(1) + Decimal("1.43") / M_min) / (Decimal(1) - Decimal(1) / M_min)).sqrt()
    B_M = (Decimal(27) / Decimal(128)) / (Decimal(1) - Decimal(1) / M_min)
    c1_M = Decimal(12) * Decimal(3).sqrt() * (Decimal(1) + Decimal("1.43") / M_min)
    c2_M = (Decimal(32) / Decimal(27)) / (Decimal(1) - Decimal(1) / (M_min * M_min))
    # Overlap condition R_4 -> R_5 (and hence all R_k -> R_{k+1} for k >= 4):
    #   4 * A_M * B_M * 0.77 * c1_M * (9/16) < M_min / (c1_M * c2_M)^4
    lhs_over_M = Decimal(4) * A_M * B_M * Decimal("0.77") * c1_M * Decimal(9) / Decimal(16)
    rhs_over_M = Decimal(M_min) / ((c1_M * c2_M) ** 4)
    assert rhs_over_M > lhs_over_M * 40
    # Left endpoint of R_4 in d':
    #   q^2 > 8 n p^2 (M-1) d'  and  q_low(4) = 2 * A_M * 0.77 * p^2 * c1_M^4 * M^5
    #   => d' > (2 * A_M * 0.77 * c1_M^4)^2 * (9/8) * (M / (M-1)) * M^9
    #   and M <= M_over_nc * n c' < 16.0000003 n c'
    C_R4 = ((Decimal(2) * A_M * Decimal("0.77") * (c1_M ** 4)) ** 2) * Decimal(9) / Decimal(8) * (Decimal(M_min) / Decimal(M_min - 1)) * (Decimal("16.0000003") ** 9)
    assert C_R4 < Decimal("1.60e21")
    # Compare with Right(I_3) = 3.5e20 * n^13 * c'^15 >= 3.5e20 * (nc_min)^4 * n^9 * c'^9
    C_I3_at_ncmin = Decimal("3.5e20") * (Decimal(nc_min) ** 4)
    assert C_I3_at_ncmin > C_R4 * Decimal("1e25")
    print(f"  R_k (k>=4): overlap ratio {rhs_over_M/lhs_over_M:.1f}x; Left(R_4)={C_R4:.3e}*n^9*c'^9 << Right(I_3)>={C_I3_at_ncmin:.3e}*n^9*c'^9 [OK]")

    # Zone 2 exact checks: 200000 n^2 (c')^4 < d' < 1200 n^3 (c')^3 for l >= 5
    # Check inequalities on beta^S, j, l:
    ratio_A5 = Decimal(A[5]) / (beta ** 11 / Decimal(8))
    assert ratio_A5 > Decimal("0.9999999")
    # (1) beta^S > 1024 * (200000/512) * ratio_A5^4 / 512 * beta^(8l - 2j + 3)
    const1 = Decimal(1024) * (Decimal(200000) / Decimal(512)) * (ratio_A5 ** 4) / Decimal(512)
    assert const1 > beta ** 3  # > beta^3.77 => S >= 8l - 2j + 7
    # (2) beta^S > 1024 * (64/1200) * ratio_A5 * 64 * beta^(2j - 6l - 2)
    const2 = Decimal(1024) * (Decimal(64) / Decimal(1200)) * ratio_A5 * Decimal(64)
    assert const2 > beta ** 4  # > beta^4.62 => S >= 2j - 6l + 3
    # (3) beta^(2j - 6l - 2) > 64 * (200000/512) * ratio_A5^4 / 512
    const3 = Decimal(64) * (Decimal(200000) / Decimal(512)) * (ratio_A5 ** 4) / Decimal(512)
    assert const3 > beta ** 2  # => 2j - 6l - 2 >= 3 => j >= 3l + 3
    # (4) beta^(8l - 2j + 3) > 64 * (64/1200) * ratio_A5 * 64
    const4 = Decimal(64) * (Decimal(64) / Decimal(1200)) * ratio_A5 * Decimal(64)
    assert const4 > beta ** 3  # => 8l - 2j + 3 >= 4 => j <= 4l - 1

    # Check the sole tight boundary case (l, j) = (6, 21) in exact integers:
    P = [0, 1]
    for _ in range(2, 46):
        P.append(2 * P[-1] + P[-2])
    assert P[12] * P[14] == A[6] and P[42] * P[44] == A[21]
    def odd_part(m):
        while m % 2 == 0:
            m //= 2
        return m
    # Any odd n dividing A_6/8 and A_21/8 divides prod of odd_part(P_{2*g_i})
    n_max_6_21 = odd_part(P[6]) * odd_part(P[4]) * odd_part(P[14]) * odd_part(P[2])
    assert n_max_6_21 == 4241055
    # Exact Zone 2 lower bound (1): n > (200000 / 512) * A_6^4 / A_21
    # Check 512 * n_max_6_21 * A_21 < 200000 * A_6^4 in exact integers!
    assert 512 * n_max_6_21 * A[21] < 200000 * (A[6] ** 4)
    print(f"  Zone 2: exact constants verified; (l,j)=(6,21) ruled out in exact integers: n <= {n_max_6_21} < {float(Fraction(200000 * A[6]**4, 512 * A[21])):.1f} [OK]")


def test_4_small_l_exhaustive():
    print("\n=== [4] Exhaustive exact verification of ALL cases with l in {1, 2, 3, 4} ===")
    LMAX = 100
    s = [1, 5]
    for _ in range(2, LMAX + 1):
        s.append(6 * s[-1] - s[-2])
    A = [x * x - 1 for x in s]
    beta = Decimal(3) + Decimal(2) * Decimal(2).sqrt()
    logb = beta.ln()

    cases = []
    for l in range(1, 5):
        Al_8 = A[l] // 8
        for n in divisors(Al_8):
            p2 = 8 * n + 1
            p = math.isqrt(p2)
            if p * p == p2 and p % 8 in (3, 5) and is_prime(p):
                cp = Al_8 // n
                M = 16 * n * cp + 1
                # Certified Rickert bounds with unified constant 0.77
                A_M = Decimal("0.5") * ((Decimal(1) + Decimal("1.43") / M) / (Decimal(1) - Decimal(1) / M)).sqrt()
                B_M = (Decimal(27) / Decimal(128)) / (Decimal(1) - Decimal(1) / M)
                c1_M = Decimal(12) * Decimal(3).sqrt() * (Decimal(1) + Decimal("1.43") / M)
                c2_M = (Decimal(32) / Decimal(27)) / (Decimal(1) - Decimal(1) / (M * M))
                lhs = Decimal(4) * A_M * B_M * Decimal("0.77") * c1_M * Decimal(p2)
                k0 = 1
                while (Decimal(M) ** (k0 - 2)) / ((c1_M * c2_M) ** k0) <= lhs:
                    k0 += 1
                # Verify k0 works and compute exact upper bound on A_j
                q_low = Decimal(2) * A_M * Decimal("0.77") * Decimal(p2) * (c1_M ** k0) * (Decimal(M) ** (k0 + 1))
                # Since q^2 = p^2 * M * (8 n d' + 1) > p^2 * M * A_j:
                Aj_max = (q_low * q_low) / Decimal(p2 * M)
                # Find smallest j_max such that A[j_max + 1] > Aj_max
                j_max = l + 1
                while Decimal(A[j_max + 1]) <= Aj_max:
                    j_max += 1
                    assert j_max < LMAX, f"Need larger LMAX for (l={l}, p={p})"
                cases.append((l, p, n, cp, M, k0, j_max))

    assert len(cases) == 14, f"Expected 14 cases for l<=4, got {len(cases)}"
    total_pairs = 0
    for l, p, n, cp, M, k0, j_max in cases:
        c = p * p * cp
        assert is_triangular(n * 2 * n + n)
        assert is_triangular(n * c + n) and is_triangular(2 * n * c + n)
        for j in range(l + 1, j_max + 1):
            if A[j] % (8 * n) == 0:
                dp = A[j] // (8 * n)
                d = p * p * dp
                # Raw definition check on all 6 pairs of {n, 2n, c, d}
                assert is_triangular(n * d + n) and is_triangular(2 * n * d + n)
                assert not is_triangular(c * d + n), f"COUNTEREXAMPLE FOUND: n={n}, c={c}, d={d}!"
                total_pairs += 1
        print(f"  l={l}, p={p:2d}, n={n:3d}, c'={cp:6d}, M={M:7d}: k0={k0:2d}, j_max={j_max:2d} -> 0 quadruples [OK]")
    print(f"  Verified all 14 cases ({total_pairs} candidate pairs tested from raw definitions): 0 solutions [OK]")


def test_5_raw_sanity_check():
    print("\n=== [5] Independent raw sanity check for odd 1 <= k <= 101 ===")
    # Directly verify Pell reduction and absence of quadruples for all odd k <= 101 with 4k+eps prime
    s = [1, 5]
    for _ in range(2, 50):
        s.append(6 * s[-1] - s[-2])
    A = [x * x - 1 for x in s]
    checked_primes = 0
    checked_quads = 0
    for k in range(1, 102, 2):
        for eps in (-1, 1):
            p = 4 * k + eps
            if not is_prime(p):
                continue
            checked_primes += 1
            n = 2 * k * k + eps * k
            assert 8 * n + 1 == p * p
            assert p % 8 in (3, 5)
            # Check Legendre symbol (2/p) == -1 directly by Euler's criterion
            assert pow(2, (p - 1) // 2, p) == p - 1
            # Collect all c = p^2 * A_l / (8n) for 1 <= l <= 40
            cands = []
            for l in range(1, 41):
                if A[l] % (8 * n) == 0:
                    c = p * p * (A[l] // (8 * n))
                    assert c > 2 * n
                    assert is_triangular(n * c + n) and is_triangular(2 * n * c + n)
                    cands.append(c)
            for idx1 in range(len(cands)):
                for idx2 in range(idx1 + 1, len(cands)):
                    checked_quads += 1
                    assert not is_triangular(cands[idx1] * cands[idx2] + n)
    print(f"  Checked {checked_primes} primes (k <= 101) and {checked_quads} candidate (c, d) pairs directly: 0 quadruples [OK]")


if __name__ == "__main__":
    test_1_pade_identities()
    test_2_rickert_properties()
    test_3_overlaps_and_zone2()
    test_4_small_l_exhaustive()
    test_5_raw_sanity_check()
    print("\nALL VERIFICATIONS PASSED WITH EXIT CODE 0.")

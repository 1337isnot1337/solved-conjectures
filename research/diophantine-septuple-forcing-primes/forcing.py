#!/usr/bin/env python3
"""Forcing primes for extensions of rational Diophantine sextuples.

  python3 forcing.py ceiling            # the character-sum ceilings
  python3 forcing.py family             # the orbit family V_n: exact checks, table, cross-check
  python3 forcing.py sample screen.csv  # all primes up to the ceiling on the 4,485-row sample

An odd prime p is *forcing* for a set T of rationals when no denominator in T is divisible by p,
two nonzero residues of T have opposite quadratic characters, and u = 0 is the only residue with
1 + a*u a square or zero for every a in T. Then p divides the numerator of every nonzero x with
all 1 + a*x rational squares (Aharodni, Lemma 1). Every assertion printed below is also asserted.
The sample part needs numpy. Run with assertions enabled.
"""
import hashlib, math, sys
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# ---------------------------------------------------------------- ceiling
def ceiling(k):
    """Least C such that no prime p >= C is forcing when T has k distinct nonzero residues mod p.

    sum_u prod_i (1 + chi(1 + c_i u)) >= p - A sqrt(p) - B, where a product of j >= 3 factors
    contributes at most (j-1) sqrt(p) for odd j and (j-2) sqrt(p) + 1 for even j, a product of two
    contributes exactly one in absolute value and a single factor contributes zero. The summand is
    2^k where every character is one and at most 2^(k-1) at the k roots.
    """
    A = sum(math.comb(k, j) * ((j - 1) if j % 2 else (j - 2)) for j in range(3, k + 1))
    B = sum(math.comb(k, j) for j in range(2, k + 1, 2))
    lhs = lambda p: p - A * math.sqrt(p) - B - k * 2 ** (k - 1) - 2 ** k
    C = next(p for p in range(3, 10 ** 6) if lhs(p) > 0 and lhs(p + 1) > lhs(p) > 0 and p > (A / 2) ** 2)
    assert all(lhs(p) > 0 for p in range(C, C + 20000))
    return C, A, B

def primes_between(lo, hi):
    return [p for p in range(lo | 1, hi + 1, 2) if p > 2 and all(p % d for d in range(3, math.isqrt(p) + 1, 2))]

def is_forcing(T, p):
    """None if some denominator is divisible by p, else whether p is forcing for T. Direct test."""
    if any(x.denominator % p == 0 for x in T):
        return None
    res = [x.numerator % p * pow(x.denominator, -1, p) % p for x in T]
    sq = {r * r % p for r in range(p)}
    if len({c in sq for c in res if c}) < 2:
        return False
    return not any(all((1 + c * u) % p in sq for c in res) for u in range(1, p))

def diophantine(T):
    def square(v):
        n = v.numerator * v.denominator
        return n >= 0 and math.isqrt(n) ** 2 == n
    return len(set(T)) == len(T) and 0 not in T and all(square(1 + T[i] * T[j]) for i in range(len(T)) for j in range(i))

# ---------------------------------------------------------------- the orbit family
ANCHORS = (Q(-55, 36), Q(-27, 20), Q(5, 9))
ROOTS = (-2673, 972, 1100)                        # Y^2 = (X+2673)(X-972)(X-1100) = X^3 + A2 X^2 + A4 X + A6
A2 = -sum(ROOTS)
A4 = ROOTS[0] * ROOTS[1] + ROOTS[0] * ROOTS[2] + ROOTS[1] * ROOTS[2]
A6 = -ROOTS[0] * ROOTS[1] * ROOTS[2]
P0, S0 = (0, 53460), (1296, 15876)
S3457 = [Q(s) for s in ("-181808800736923360/103234096766200689 -55/36 -27/20 "
                        "1472041960599823717/3004892616524890580 5/9 "
                        "16496323485300585792/29072855521122340205").split()]

def add(P1, P2, m=None):
    """Chord and tangent law; m is a prime modulus or None for exact rationals. None is the origin."""
    if P1 is None: return P2
    if P2 is None: return P1
    inv = (lambda x: pow(x % m, -1, m)) if m else (lambda x: 1 / Q(x))
    (x1, y1), (x2, y2) = P1, P2
    if (x1 - x2) % m == 0 if m else x1 == x2:
        if (y1 + y2) % m == 0 if m else y1 + y2 == 0: return None
        lam = (3 * x1 * x1 + 2 * A2 * x1 + A4) * inv(2 * y1)
    else:
        lam = (y2 - y1) * inv(x2 - x1)
    x3 = lam * lam - A2 - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3 % m, y3 % m) if m else (x3, y3)

def rule(n):
    """Predicted set of forcing primes >= 11 for V_n, odd |n| >= 3."""
    s = {11, 13, 59, 73}
    if n % 3: s |= {31, 37}
    if n % 38 in (5, 33): s |= {239}
    return s

def family():
    for x in (-2, 0, 3, 7):
        assert (x + 2673) * (x - 972) * (x - 1100) == x ** 3 + A2 * x * x + A4 * x + A6
    P, S = (Q(P0[0]), Q(P0[1])), (Q(S0[0]), Q(S0[1]))
    S2 = add(S, S)
    assert add(S2, S) is None
    twoP = add(P, P); fourP = add(twoP, twoP)
    exact = {}
    cur = P
    for n in range(3, 90, 2):
        cur = add(cur, twoP)
        exact[n] = list(ANCHORS) + [add(cur, T)[0] / 1485 for T in (None, S, S2)]
    assert sorted(exact[5]) == sorted(S3457)
    assert all(diophantine(exact[n]) for n in range(3, 20, 2))
    print("V_5 = S3457, and V_3, ..., V_19 are rational Diophantine sextuples")

    C = ceiling(6)[0]
    table = {}
    for p in primes_between(13, C - 1):                       # good reduction, 1485 and 36, 20, 9 are units
        anc = [x.numerator % p * pow(x.denominator, -1, p) % p for x in ANCHORS]
        sq = bytearray(p)
        for r in range(p): sq[r * r % p] = 1                  # square or zero
        if any(sq[(1 + c * c) % p] for c in anc):             # u = anchor would survive
            continue
        Pp, Sp = (0, P0[1] % p), (S0[0] % p, S0[1] % p)
        S2p = add(Sp, Sp, p)
        mult = [None, Pp]
        while mult[-1] is not None: mult.append(add(mult[-1], Pp, p))
        r = len(mult) - 1                                     # order of P modulo p
        period = r if r % 2 == 0 else 2 * r
        i1485 = pow(1485, -1, p)
        base = [u for u in range(1, p) if all(sq[(1 + c * u) % p] for c in anc)]
        good, poles = [], []
        for n in range(1, period, 2):
            pts = [add(mult[n % r], T, p) for T in (None, Sp, S2p)]
            if None in pts: poles.append(n); continue
            ent = [q[0] * i1485 % p for q in pts]
            nz = [c for c in anc + ent if c]
            if len({sq[c] and c != 0 and pow(c, (p - 1) // 2, p) == 1 for c in nz}) < 2: continue
            if not any(all(sq[(1 + c * u) % p] for c in ent) for u in base): good.append(n)
        if good: table[p] = (r, period, good, poles)
    for p, (r, period, good, poles) in table.items():
        print(f"p = {p}: order of P is {r}; forcing for odd n mod {period} in {good}; pole classes {poles}")
    assert set(table) == {13, 31, 37, 59, 73, 239}
    for p in (13, 59, 73):
        assert table[p][2] == list(range(1, table[p][1], 2)) and not table[p][3]
    for p in (31, 37):
        assert table[p][1] == 18 and table[p][2] == [1, 5, 7, 11, 13, 17] and table[p][3] == [3, 9, 15]
    assert table[239][1] == 38 and table[239][2] == [5, 33]
    print(f"no other prime from 13 to {C - 1} is forcing for any odd n")

    # the prime 11: multiplicative reduction, P reduces to the node and 4P to the origin
    val = lambda x, p: next(v for v in range(-9, 9) if (x * Q(p) ** (-v)).denominator % p and (x * Q(p) ** (-v)).numerator % p)
    assert val(Q(1100 + 2673), 11) == 1 and (972 + 2673) % 11 and (1100 - 972) % 11
    assert val(fourP[0], 11) == -2 and val(twoP[0], 11) == 0
    for n in range(3, 90, 2):
        got = {p for p in primes_between(7, 251) if is_forcing(exact[n], p)}
        assert got == rule(n), (n, sorted(got))
        res11 = sorted(x.numerator % 11 * pow(x.denominator, -1, 11) % 11 for x in exact[n][3:])
        assert res11 == [0, 1, 10]
    print("exact cross-check: for every odd n from 3 to 89 the forcing primes from 7 to 251 are",
          "11 13 59 73, with 31 37 unless 3 | n, and 239 iff n = +-5 mod 38")
    prods = sorted({math.prod(rule(n)) for n in range(3, 400, 2)})
    assert prods == [615901, 147200339, 706438447, 168838788833]
    print("forced products in the family:", prods, "| first n with the largest:", [n for n in range(3, 120, 2) if math.prod(rule(n)) == prods[-1]])

    # denominators: prime factors outside {2, 3, 5, 11} are 1 mod 3 and squares mod 11
    count = 0
    for n in (3, 5):
        for z in exact[n][3:]:
            d = z.denominator
            if d % 5 == 0 and math.isqrt(d // 5) ** 2 == d // 5: d //= 5
            root = math.isqrt(d); assert root * root == d
            q = 2
            while q * q <= root and q < 2 * 10 ** 6:
                if root % q == 0:
                    root //= q
                    if q not in (2, 3, 5, 11):
                        assert q % 3 == 1 and pow(q, 5, 11) == 1; count += 1
                else: q += 1
            if root > 1 and root not in (2, 3, 5, 11):
                assert root % 3 == 1 and pow(root, 5, 11) == 1; count += 1
    print(f"denominators of the orbit entries of V_3 and V_5: {count} prime factors, all 1 mod 3 and squares mod 11")

# ---------------------------------------------------------------- the sample
SCREEN_SHA = "c744cfa36006fcf6364039c704e44a83ff2f8f9d7917a66e64fb0b53966330d7"

def sample(path):
    import csv
    import numpy as np
    data = open(path, "rb").read()
    assert hashlib.sha256(data).hexdigest() == SCREEN_SHA, "unexpected input table"
    rows = list(csv.DictReader(data.decode().splitlines()))
    T = [[Q(s) for s in r["canonical_values"].split()] for r in rows]
    assert len(T) == 4485 and all(len(t) == 6 and diophantine(t) for t in T)
    C = ceiling(6)[0]
    found = [[] for _ in T]
    for p in primes_between(3, C - 1):
        chi = np.zeros(p, dtype=np.int8); chi[(np.arange(1, p, dtype=np.int64) ** 2) % p] = 1
        sqz = chi.copy(); sqz[0] = 1
        U = np.arange(1, p, dtype=np.int64)
        for i, t in enumerate(T):
            if any(x.denominator % p == 0 for x in t): continue
            res = [x.numerator % p * pow(x.denominator % p, -1, p) % p for x in t]
            nz = [c for c in res if c]
            if len({int(chi[c]) for c in nz}) < 2: continue
            if any(sqz[(1 + c * c) % p] for c in nz): continue          # u = entry would survive
            ok = np.ones(p - 1, dtype=bool)
            for c in set(res):
                ok &= sqz[(1 + c * U) % p].astype(bool)
                if not ok.any(): break
            if not ok.any(): found[i].append(p)
    assert all([p for p in f if p < 368] == [int(x) for x in r["primes"].split()] for r, f in zip(rows, found))
    extra = sorted((p, r["id"]) for r, f in zip(rows, found) for p in f if p >= 368)
    assert extra == [(373, "S0435"), (541, "S1913")]
    assert is_forcing(T[[r["id"] for r in rows].index("S1913")], 541)
    best = max(zip(rows, found), key=lambda rf: math.prod(rf[1]))
    assert best[0]["id"] == "S3457" and best[1] == [11, 13, 31, 37, 59, 73, 239]
    print(f"4,485 sextuples, every odd prime up to {C - 1}: the table below 368 is reproduced exactly;")
    print("further forcing primes:", extra, "| rows with a forcing prime:", sum(bool(f) for f in found),
          "| distinct forcing primes:", len({p for f in found for p in f}))

if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "ceiling":
        for k in range(2, 7): print("distinct nonzero residues", k, "-> no forcing prime >=", ceiling(k)[0])
    elif cmd == "family": family()
    elif cmd == "sample": sample(sys.argv[2])
    else: raise SystemExit(__doc__)

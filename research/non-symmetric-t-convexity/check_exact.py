"""Exact cross-check of the lattice step (Lemma 1) for t in Q and in Q(sqrt D). Standard library only.
For x in A ∩ B with several denominators it lists all y in L ∩ B, L = O + Ox, and finds a move y = t u + s v
with u < y < v, one of u, v in O ∩ B* and the other in L ∩ B, exactly as in the proof."""
import sys, itertools
from fractions import Fraction as Q
from math import sqrt, floor, ceil

def need(c, msg):
    if not c: print("FAIL", msg); sys.exit(1)

class F:                                  # a + b sqrt(D); D = 0 means the field Q
    D = 0
    __slots__ = ("a", "b")
    def __init__(s, a, b=0): s.a, s.b = Q(a), Q(b)
    def __add__(s, o): return F(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return F(s.a - o.a, s.b - o.b)
    def __mul__(s, o): return F(s.a * o.a + F.D * s.b * o.b, s.a * o.b + s.b * o.a)
    def inv(s): n = s.a ** 2 - F.D * s.b ** 2; return F(s.a / n, -s.b / n)
    def __truediv__(s, o): return s * o.inv()
    def sign(s):                          # exact sign in the given real embedding
        if s.b == 0: return (s.a > 0) - (s.a < 0)
        x = (s.a > 0) - (s.a < 0); y = 1 if s.b > 0 else -1
        if x == y or x == 0: return y
        return x if s.a ** 2 > F.D * s.b ** 2 else y
    def conj(s): return F(s.a, -s.b)
    def key(s): return (s.a, s.b)
def absle(z, r):                          # |z| <= r, r rational
    return (F(r) - z).sign() >= 0 and (z + F(r)).sign() >= 0
def integral(z): return z.a.denominator == 1 and z.b.denominator == 1

def run(D, t, dens):                      # O = Z[sqrt D] with D = 2, 3 mod 4, or O = Z
    F.D = D; s = F(1) - t; quad = D != 0
    need(t.sign() > 0 and s.sign() > 0, "t in (0,1)")
    r1, r2 = t / s, s / t
    d = next(d for d in range(1, 10 ** 4) if all(integral(F(d) * w * r) for w in ([F(1), F(0, 1)] if quad else [F(1)]) for r in (r1, r2)))
    rho = Q(d) * (ceil(1 + sqrt(D)) if quad else 1) # d O contained in Lambda; balls of radius rho meet all cosets of d O
    emb = lambda z: [abs(float(z.a) + e * float(z.b) * sqrt(D)) for e in ((1, -1) if quad else (1,))]
    kap = Q(max(1, ceil(max(emb(r1) + emb(r2)))))
    R1, R2 = 3 * kap * rho, kap * rho; S1, S2 = R1 + 3 * rho, kap * rho + kap ** 2 * rho + rho
    inB = lambda z: absle(z, R1) and (not quad or absle(z.conj(), R2))
    inBs = lambda z: absle(z, S1) and (not quad or absle(z.conj(), S2))
    count = moves = 0
    for N in dens:
        for num in ([(1, 0)] if not quad else [(1, 0), (1, 1)]):
            x = F(Q(num[0], N), Q(num[1], N))
            # L = O + O x in coordinates (1/N) Z^2, as residues modulo O
            gens = [x] + ([x * F(0, 1)] if quad else [])
            cls = set()
            for c in itertools.product(range(N), repeat=len(gens)):
                z = F(0)
                for k, g in zip(c, gens): z = z + F(k) * g
                cls.add((z.a % 1, z.b % 1))
            inL = lambda z: (z.a % 1, z.b % 1) in cls
            need(inB(x), "x in B")
            m = float(R1); m2 = float(R2)
            for ca, cb in cls:
                ra = range(floor(-(m + m2) / 2) - 1, ceil((m + m2) / 2) + 1) if quad else range(floor(-m) - 1, ceil(m) + 1)
                rb = range(floor(-(m + m2) / 2 / sqrt(D)) - 1, ceil((m + m2) / 2 / sqrt(D)) + 1) if quad else [0]
                step = max(1, len(ra) * len(rb) // 60)
                for i, j in list(itertools.product(ra, rb))[::step]:
                    y = F(ca + i, cb + j)
                    if not inB(y): continue
                    count += 1; right = y.sign() <= 0; c1, c2 = (t, s) if right else (s, t)
                    # find w in O with (y - c1 w)/c2 in L, first modulo d O
                    w0 = next((w for w in (F(a, b) for a in range(d) for b in (range(d) if quad else [0])) if inL((y - c1 * w) / c2)), None)
                    need(w0 is not None, "congruence solvable")
                    # target for q = +-(y - w): first coordinate 2 rho, conjugate as in the proof
                    e = 1 if right else -1
                    tgt2 = (y.conj() * (c2 / c1).conj()) if quad else F(0)
                    # w = y - e q,  q1 near 2 rho, e q' near -(c2/c1)' y'
                    W1 = float(y.a) + float(y.b) * sqrt(D) - e * 2 * float(rho)
                    W2 = (float(y.a) - float(y.b) * sqrt(D) + float(tgt2.a) + float(tgt2.b) * sqrt(D)) if quad else 0
                    A0, B0 = ((W1 + W2) / 2, (W1 - W2) / 2 / sqrt(D)) if quad else (W1, 0)
                    ia, ib = round((A0 - float(w0.a)) / d), round((B0 - float(w0.b)) / d) if quad else 0
                    w = F(w0.a + d * ia, w0.b + d * ib); z = (y - c1 * w) / c2
                    need(integral(w) and inBs(w), "absorbed point in O and B*")
                    need(inL(z) and inB(z), "other point in L and B")
                    need((t * w + s * z if right else t * z + s * w).key() == y.key(), "y = t u + s v")
                    need(((y - w).sign(), (z - y).sign()) == ((1, 1) if right else (-1, -1)), "order u < y < v")
                    moves += 1
    need(moves == count and count > 0, "all points treated")
    print("ok", f"D={D} t={t.a}+{t.b}*sqrt(D)", "points", count)

# (D, t, denominators of x); the denominators avoid the primes of P, as x in A requires
T = [(0, F(1) / F(3), (1, 5, 7, 9, 25)), (0, F(2) / F(5), (1, 5, 7, 11, 25)), (0, F(6) / F(7), (1, 5, 7, 49)),
     (2, F(-1, 1), (1, 3, 5)), (2, F(0, Q(1, 2)), (1, 2, 3, 5)), (3, F(-1, 1), (5, 7)), (6, F(-2, 1), (1, 5, 7))]
for D, t, dens in T: run(D, t, dens)
# With a denominator that A excludes, the congruence must have no solution for some y.
class Stop(Exception): pass
def need(c, msg):
    if not c: raise Stop(msg)
for D, t, N in ((0, F(1) / F(3), 2), (0, F(2) / F(5), 3), (6, F(-2, 1), 3), (3, F(-1, 1), 2)):
    try: run(D, t, (N,)); print("FAIL: excluded denominator accepted", D, N); sys.exit(1)
    except Stop as e:
        if str(e) != "congruence solvable": print("FAIL", e); sys.exit(1)
        print("ok", f"D={D} denominator {N} is excluded")

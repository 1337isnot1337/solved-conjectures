"""Checks for PROOF.md. The proof does not depend on them.

1. Every numerical inequality used in Sections 2 to 5, in exact integer or rational
   arithmetic, for all t <= T, m <= M and several orders n >= 5000kt.
2. Lemma 2 on all subsets of [v], v <= 13.
3. Lemma 3 and the counting bound behind it on random t-intersecting families.
4. The degrees in the sharpness example.
Run: python3 -B verify.py [T] [M]
     python3 -B verify.py long t m [sections]   (one larger pair; Case 2 of Step 4
     needs m > 199t; sections is a string such as 45, by default 2345)
"""
import random
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb

LONG = len(sys.argv) > 1 and sys.argv[1] == "long"
T = int(sys.argv[1]) if len(sys.argv) > 1 and not LONG else 12
M = int(sys.argv[2]) if len(sys.argv) > 2 and not LONG else 40


def C(a, b):
    return comb(a, b) if 0 <= b <= a else 0


count = 0


def need(ok, *info):
    global count
    count += 1
    assert ok, info


def section2(n, t, m):
    N = n - t - 1
    E = C(N - 1, m - 1)
    need(N - 2 * m >= 4998 * (t + m) * t and 2 * (N - 2 * m) >= N, "3")
    if m == 1:
        return
    need(C(N-3, m-1) > 4 * t * C(N-2, m-2), "I", n, t, m)
    need(E - C(N-3, m-1) <= 2 * C(N-2, m-2) and (N-1) * C(N-2, m-2) == (m-1) * E, "I2")
    need(2 * (t + 1) * (m - 1) <= N - 1, "I3")
    for s in range(3, m + 1):
        need(C(N-1-s, m-1) >= 4 * t * C(N-s, m+1-s), "II", n, t, m, s)
    if m >= 4:
        h = (m - 1) // 2
        need(t * 2**(m+2) * C(N, h) <= C(N-m-1, m-1), "III", n, t, m)


def section3(n, t, m):
    N, D, tau = n - t, C(n-t-1, m-1), 4*t + 2
    lam = Q(N, m)
    need(lam >= 4999 * t, "Lambda")
    s = min(tau, m + 1)
    need(C(N, m) - C(N-s, m) <= s * D, "union")
    for i in range(1, t + 1):
        need(Q(C(N-m-1, i-1), C(m+i, i-1)) <= lam**(i-1), "quotient")
    need(sum(C(t, i) * lam**(i-1) for i in range(1, t+1)) <= t * (2*lam)**(t-1), "5")
    if tau > m:
        return
    top, den = t * (2*N)**(t-1), m**(t-1)
    need(top * C(N-tau, m+1-tau) <= den * D, "part 1")
    for s in range(tau, m + 2):
        need(den * C(N-1-s, m-1) >= 4 * top * C(N-s, m+2-s), "A", n, t, m, s)
    h = m // 2
    need(top * 2**(m+3) * C(N, h) <= den * C(N-m-2, m-1), "B", n, t, m)


def section4(n, t, m):
    D = C(n-t-1, m-1)
    total = sum(C(t+2*i, i) * C(n-t-i, m-i) for i in range(1, m+1))
    need(total <= 4 * t * D, "8", n, t, m)


def section5(n, t, m):
    if m < 2:
        return
    k, D = t + m, C(n-t-1, m-1)
    J, L = m // 2 + 1, n - k - 2
    inQ = [C(k+2, i) for i in range(m + 1)]
    out = [C(L, i) for i in range(m + 1)]
    small = [[C(a, i) for i in range(a + 1)] for a in range(m - 1)]
    H = sum(inQ[m+2-j] * out[m-j] for j in range(J+1, m+1))
    need(16 * H <= D, "a", n, t, m)
    for jj in range(2, J + 1):
        # rho = m + 2 - j - jj, so m + 2 - j = rho + jj
        R = out[jj-2] * sum(inQ[m+2-j] * small[m-jj][m+2-j-jj] for j in range(2, m + 2 - jj))
        need(16 * R <= D, "b", n, t, m, jj)
        need(2 * (m + 2 - jj) > m, "Z")
    caps, run = {}, 0
    for i in range(m, 1, -1):
        run += inQ[i] * out[m-i]
        caps[i] = run
    # f_j: the bound of Lemma 3 and |F| <= 13tD. The largest possible weighted sum puts
    # as many members as allowed on the highest levels.
    left, total = 13 * t * D, 0
    for j in range(J, 1, -1):
        need(caps[j] * n**(j-1) <= 2 * inQ[j] * m**(j-1) * D, "f_j", n, t, m, j)
        f = min(caps[j], left)
        left -= f
        total += j * f
    need(8 * total <= 3 * m * D, "11", n, t, m)


def mu(A, v):
    best = walk = 0
    for i in range(1, v + 1):
        walk += 1 if i in A else -1
        best = max(best, walk)
    return best


def partner(A, v):
    open_, new, free = [], set(A), 0
    for i in range(1, v + 1):
        if i not in A:
            open_.append(i)
        elif open_:
            new.remove(i)
            new.add(open_.pop())
        else:
            free += 1
    return new, free


def lemma2():
    for v in range(1, 14):
        for a in range(v + 1):
            hist = [0] * (v + 2)
            for A in combinations(range(1, v+1), a):
                A = set(A)
                m_ = mu(A, v)
                B, free = partner(A, v)
                need(len(B) == a and len(A & B) == m_ == free, "2i")
                hist[m_] += 1
            for h in range(max(0, 2*a - v), v + 1):
                need(sum(hist[h:]) == C(v, a - h), "2ii", v, a, h)


def lemma3(rounds):
    rng = random.Random(9)
    for _ in range(rounds):
        t = rng.randint(1, 3)
        m = rng.randint(1, 4)
        k = t + m
        n = rng.randint(3*k + 2, 3*k + 5) if k > 4 else rng.randint(3*k + 2, 3*k + 8)
        X = set(range(k + 2))
        fam = []
        core = rng.sample(range(n), min(n, t + 2*rng.randint(0, m)))
        for _ in range(rng.randint(50, 600)):
            size = rng.randint(0, min(k, len(core)))
            F = set(rng.sample(core, size))
            F |= set(rng.sample([p for p in range(n) if p not in F], k - size))
            if all(len(F & G) >= t for G in fam) and F not in fam:
                fam.append(F)
        for j in range(0, (m + 2)//2 + 1):
            size = sum(len(F & X) == t + j for F in fam)
            need(size <= sum(C(k+2, i) * C(n-k-2, m-i) for i in range(j, m+1)), "3", n, k, t, j)


def sharp():
    for t in range(1, 7):
        for k in range(t + 2, t + 12):
            m = k - t
            for n in range(k + 2, (t + 1) * m + 6):
                r = n - t - 2
                outside = C(t+2, t+1) * C(r-1, m-2) + C(r-1, m-3)
                inside = C(t+1, t) * C(r, m-1) + C(r, m-2)
                bound = C(n-t-1, m-1)
                need((outside > bound) == (n <= (t+1)*m), "sharp", n, k, t)
                need(inside > bound, "sharp core", n, k, t)


if LONG:
    t, m = int(sys.argv[2]), int(sys.argv[3])
    parts = sys.argv[4] if len(sys.argv) > 4 else "2345"
    for n in (5000*(t+m)*t, 5000*(t+m)*t*m):
        for part in parts:
            {"2": section2, "3": section3, "4": section4, "5": section5}[part](n, t, m)
    print("t =", t, "m =", m, "sections", parts, "·", count, "checks passed")
    sys.exit()

for t in range(1, T + 1):
    for m in range(1, M + 1):
        k = t + m
        for n in (5000*k*t, 5000*k*t + 1, 20000*k*t, 5000*k*k*t*t):
            section2(n, t, m)
            section3(n, t, m)
            section4(n, t, m)
            section5(n, t, m)
print("inequalities checked for t <=", T, "m <=", M, "·", count)
lemma2()
print("Lemma 2 on all subsets ·", count)
lemma3(300)
print("Lemma 3 on random families ·", count)
sharp()
print("sharpness example ·", count, "checks passed")

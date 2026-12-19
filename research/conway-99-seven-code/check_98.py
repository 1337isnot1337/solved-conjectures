"""Replay the paired polynomial test in MARKS.md with exact integer cuts."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, comb, isqrt


def polynomial(p, x):
    y = 0
    for a in p:
        y = x*y + a
    return y


def derivative(p):
    return [(len(p)-1-i)*a for i, a in enumerate(p[:-1])]


def prefix(p, n):
    """Derivative of order n-j divided by (n-j)! from j+1 coefficients."""
    j = len(p)-1
    return [a*comb(n-i, j-i) for i, a in enumerate(p)]


def powers(p, m):
    """Newton sums through m for a monic polynomial in descending order."""
    s = [len(p)-1]
    for j in range(1, m+1):
        v = j*p[j] if j < len(p) else 0
        s.append(-v-sum(p[i]*s[j-i] for i in range(1, min(j, len(p)))))
    return s


# The bisections suggest test points only. No root or interval assertion
# enters any rejection. Every tested inequality holds on the entire line.
BITS = 13
D = 1 << BITS


def value(p, x):
    """D^deg(p) times p(x/D)."""
    v = 0
    for i, a in enumerate(p):
        v = v*x + (a << (BITS*i))
    return v


def probes(p, previous):
    out = []
    for i, (a, b) in enumerate(zip([-4*D]+previous, previous+[4*D])):
        while b-a > 1:
            c = (a+b)//2
            if value(p, c)*(-1)**(len(p)-1-i) > 0:
                a = c
            else:
                b = c
        out.append(a)
    return out


def bounds(p, q, points, cap, vary_q):
    """Enclose the unknown integer constant term in p or q (currently 0)."""
    lo, hi = -cap, cap
    dp, dq = derivative(p), derivative(q)
    for r in points:
        for x in (r-1, r+2, r, r+1):
            u, v = value(dp, x), value(dq, x)
            a, b = value(p, x), value(q, x)
            if vary_q:
                # p[0]*q(x)^2 <= q[0]*(p'(x)*q(x)-p(x)*q'(x)).
                y = q[0]*u
                disc = y*y - 4*q[0]*p[0]*a*v
                if disc < 0:
                    return 1, 0
                z = isqrt(disc)
                h = y-2*p[0]*b
                step = (2*p[0]) << (BITS*(len(q)-1))
                lo = max(lo, -((z-h)//step))
                hi = min(hi, (h+z)//step)
            else:
                # Here q = p'. Use p'^2 - p*p'' >= 0.
                h = u*b-v*a
                slope = (-v) << (BITS*(len(p)-1))
                if slope > 0:
                    lo = max(lo, -(h//slope))
                elif slope < 0:
                    hi = min(hi, h//(-slope))
                elif h < 0:
                    return 1, 0
            if hi < lo:
                return 1, 0
    return lo, hi


def trace_four(t, k, V, f):
    # The 53 forced eigenvalues of A are 3. There are 44-k copies of -4.
    p = powers(f, 4)
    p[0] = 45
    tr = sum(comb(4, j)*(-4)**(4-j)*p[j] for j in range(5)) + 53*81
    return (tr-2*(98*196-27*t+V)+98*14-t) % 8 == 0


def pairs(t, k, N):
    S = F(9*t-98, 9)
    if k == 1:
        if t != 14:
            return
        yield [9, -28], [1, -21, 56], 0
        return

    def extend(g, W, f, points, V):
        j = len(g)
        p = prefix(g+[0], k)
        cap = 9*comb(k, j)*4**j
        lo, hi = bounds(p, derivative(p), points, cap, False)
        if j == 2:
            c = 7*(t-14)//2
            lo, hi = max(lo, c), min(hi, c)
        # 81 f_j = 9 g_j - 161 g_{j-1} + W_{j-2}.
        a, rem = divmod(161*g[-1]-W[-1], 9)
        if rem:
            return
        step = 18 if j % 2 else 9
        if step == 18 and a % 2:
            a += 9
        for c in range(lo+(a-lo) % step, hi+1, step):
            v = (9*c+W[-1]-161*g[-1])//81
            if j == k:
                if c % 2 or abs(c) < 10 or c*c*k**k > 81*N**k:
                    continue
                if not 0 < F(v+2*g[-1], c) < F(1, 9):
                    continue
            if j == 3 and powers([F(u, 9) for u in g+[c]], 3)[3]**2 >= N**3:
                continue
            if j == 4 and not trace_four(t, k, V, f+[v]):
                continue
            p[-1] = c
            xs = probes(p, points)
            q = prefix(W+[0], k-1)
            cap = (9*t-98)*comb(k-1, j-1)*4**(j-1)
            low, high = bounds(p, q, xs, cap, True)
            if high < low:
                continue
            if j == k:
                if not low <= -c <= high:
                    continue
                if k == 2:
                    V, rem = divmod(28*(t-14)+c, 9)
                    if rem or V < 0 or V % 2:
                        continue
                if trace_four(t, k, V, f+[v, -2*c]):
                    yield g+[c], f+[v, -2*c], V
            elif j == 2:
                # |s^T T s| <= sqrt(N)*S with sqrt(N) < 4.
                for u in range(0, ceil(11*S)+1, 2):
                    z = 28*(t-14)-9*u
                    if low <= z <= high and (7*S-F(63*t+98, 81)-u)**2 <= N*S*S:
                        yield from extend(g+[c], W+[z], f+[v], xs, u)
            else:
                # W_{j-1} even and congruent to 161 g_j modulo 9.
                z = 161*c
                if z % 2:
                    z += 9
                for w in range(low+(z-low) % 18, high+1, 18):
                    yield from extend(g+[c], W+[w], f+[v], xs, V)

    yield from extend([9, -28], [9*t-98], [1, -21], [28*D//(9*k)], None)


def row_test(t, V, g, f):
    alpha = 9-81*F(f[-2]+2*g[-2], g[-1])
    B = 81*F(polynomial(f, 7), polynomial(g, 7))+98
    C = (B+1)/7
    E = (C+alpha)/7
    L = ceil(98-1/(E/81+(1+C/9)**2/(98-B)))

    # 1^T (xI-4I-A)^(-1) 1 = (x-7)g/f - 9.
    w = []
    for j in range(4):
        a = g[j+1] if j+1 < len(g) else 0
        b = g[j] if j < len(g) else 0
        c = f[j+1] if j+1 < len(f) else 0
        w.append(a-7*b-9*c-sum(f[i]*w[j-i] for i in range(1, min(j+1, len(f)))))
    assert w[:3] == [98, 18*98-t, 18**2*98-35*t+V]
    r = w[3]-40*w[2]+468*w[1]-1296*w[0]
    M = next(d for d in range(99*98+1) if r >= -2*d*(d+t))
    tr3 = powers(f, 3)[3]-12*powers(f, 2)[2]+48*21-64*45+53*27
    U = 14*98+t+F(t+V, 9)-tr3
    if U >= 2*L+F(10*t-8*V, 9)+4*M:
        return V, r, L, U, alpha


def verify():
    sizes = Counter()
    kept = []
    for t in range(12, 27, 2):
        N = F(784-63*(t-14), 81)
        S = F(9*t-98, 9)
        for k in range(1, 45):
            if k*N < F(784, 81) or 81*(N/k)**k < 1:
                continue
            assert k <= 15 and t <= 22
            # Test the eigenvalue enclosure used for the active row bound.
            mu = F(28, 9*k)
            rad = (N-k*mu**2)*F(k-1, k)
            assert rad <= (3+mu)**2
            if 81*(N/k)**k < 100:
                continue
            h = next(i for i in range(99) if 9*i >= 98 or (98-9*i)**2 <= 90*S)
            assert h == {12: 10, 14: 10, 16: 9, 18: 9, 20: 8, 22: 8}[t]
            lim = F(63*h+260, 90)-7+mu
            assert lim > 0 and rad < lim**2
            for g, f, V in pairs(t, k, N):
                sizes[t] += 1
                row = row_test(t, V, g, f)
                if row:
                    assert t == 14
                    kept.append((row, g, f))
    print("Spectral pairs by degree deficit sum", dict(sizes))
    for row, g, f in kept:
        print("V, r, L, U, alpha =", *(str(z) for z in row), "g =", g, "f =", f)
    assert sorted(row for row, _, _ in kept) == [
        (0, 14, 14, F(392, 9), F(9, 28)),
        (2, 2, 21, F(502, 9), F(9, 10)),
        (4, -14, 20, 56, F(9, 10)),
        (6, -34, 20, F(614, 9), F(9, 10)),
        (10, -76, 27, F(672, 9), F(18, 11)),
    ]
    for (V, *_), g, f in kept:
        if V in (6, 10):
            d = 3 if V == 6 else 4
            H = [9*x-y+18*z for x, y, z in zip(f, g+[0], [0]+g)]
            p = [1, d]
            for _ in range(d):
                p = [a-b for a, b in zip(p+[0], [0]+p)]
            assert H == [0]+p+[0]


if __name__ == "__main__":
    verify()

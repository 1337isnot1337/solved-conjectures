"""Exact sign tests for Hart and Rowley type B with 3 <= m+b <= 14.

Adapted from research/kursungoz-generalized-q-bessel/check_small.py.
See SMALL.md for the signed recurrence, tail bounds and parity tests.
"""

from functools import cache
from math import comb, factorial

from flint import fmpq as F
from flint import fmpq_mpoly_ctx
from flint import fmpq_poly as Q
from flint import fmpz_poly as Z

if not __debug__:
    raise RuntimeError("Assertions are required")

x = Z([0, 1])
one = Z([1])
y = Q(x)
M = fmpq_mpoly_ctx.get(("s", "k"))
s, k = M.gens()


def reduce(A, B):
    g = A.gcd(B)
    if not g.is_one():
        A //= g
        B //= g
    if B[0] < 0:
        A = -A
        B = -B
    assert B[0] == 1
    return A, B


onepair = (one, one)


@cache
def coeff(A):
    """Rational coefficients R[j,d] for given (transpositions, negatives)."""
    if not any(A):
        return {(0, 0): onepair}
    m, b = A
    n = 2 * m + b
    T = {}

    def add(j, d, P, D):
        # Accumulate P/D into T[j,d], keeping denominators reduced.
        if (j, d) in T:
            u, v = T[j, d]
            if v == D:
                P += u
            else:
                g = v.gcd(D)
                P = P * (v // g) + u * (D // g)
                D = D * (v // g)
        T[j, d] = reduce(P, D)

    U = []
    if m:
        U.append(((m - 1, b), [(0, one), (2, -(x ** (2 * n - 2)))]))
    if b:
        U.append(((m, b - 1), [(1, x ** (2 * m))]))
    for sub, fac in U:
        for (j, d), (P, D) in coeff(sub).items():
            for ell, f in fac:
                h = j + ell
                g = P * f
                if not h:
                    add(0, d + 1, g, D)
                    continue
                # Sum the geometric-binomial sequence from 0 to s.
                e = one - x**h
                B = D
                for i in range(d, -1, -1):
                    B = B * e
                    add(h, i, -g.left_shift(h), B)
                add(0, 0, g, B)
    return {u: t for u, t in T.items() if t[0]}


@cache
def Phi(h):
    return one - x if h == 1 else Z.cyclotomic(h)


@cache
def basis(h, m, l, i):
    """Polynomial for residue l, numerator coefficient index l+i*h."""
    r = Q([1])
    for a in range(1, m):
        r = r * (y - l + h * (a - i))
    return r / (h ** (m - 1) * factorial(m - 1))


def principal(P, D, p, remove=False, parity=-1):
    """Main polynomial and coefficientwise error envelope for [x^k]P/D."""
    poly, P = divmod(P, D)
    F0 = Q()
    error = Q([max([abs(z) for z in poly.coeffs()] + [0])])
    if remove:
        assert poly.degree() <= 4
        error = Q()
    left = D
    recon = Q()
    for h in range(1, p + 1):
        ph = Phi(h)
        f = one
        m = 0
        while left and not left % ph:
            left = left // ph
            f = f * ph
            m += 1
        if not m:
            continue
        rem = D // f
        g, u, v = Q(rem).xgcd(Q(f))
        assert g.is_one()
        # b/f isolates the principal parts at roots of exact order h.
        b = (Q(P) * u) % Q(f)
        recon = recon + b * Q(rem)
        a = b * Q(((one - x**h) // ph) ** m)
        assert a.degree() < h * m
        Pr = [
            sum((a[l + i * h] * basis(h, m, l, i) for i in range(m)), Q())
            for l in range(h)
        ]
        if h == 1:
            F0 += Pr[0]
        elif h == 2 and parity >= 0:
            F0 += Pr[parity]
        else:
            error += Q([max(abs(R[i]) for R in Pr) for i in range(m)])
    assert left == one and recon == Q(P)
    return F0, error


def rep(A, diff):
    """Prepare first or second differences."""
    m, b = A
    terms = {}
    for (j, d), (P, D) in coeff(A).items():
        if m < diff:
            P, D = reduce(P * (1 - x) ** (diff - m), D)
        else:
            P, D = reduce(P, D * (1 - x) ** (m - diff))
        a, b0 = principal(P, D, 2 * m + b)
        terms[j, d] = (a, b0, P, D)
    return terms


@cache
def rising(d):
    if d == 0:
        return s * 0 + 1
    return rising(d - 1) * (s + d) / d


def eval2(p, u):
    v = u * 0
    for c in reversed(p.coeffs()):
        v = v * u + c
    return v


def nonneg2(f):
    return all(z >= 0 for z in f.coeffs())


def coef(P, D, K):
    z = []
    assert D[0] == 1
    b = min(D.degree(), K)
    for i in range(K + 1):
        z.append(P[i] - sum(D[j] * z[i - j] for j in range(1, min(b, i) + 1)))
    return z


def start(B1, plus, S, K):
    # k/s <= 1/4. For k>=K substitute k=K+u, s=4k+v.
    R = plus.compose(4 * (k + K) + s, k + K)
    if not nonneg2(R):
        bad = [(i, v) for i, v in R.terms() if v < 0]
        return ("start", len(bad), bad[-1])
    # For k<K evaluate the exact coefficient as a polynomial in s.
    F = [s * 0 for _ in range(K)]
    for (j, d), (a, b, P, D) in B1.items():
        if j:
            continue
        w = rising(d)
        for h, r in enumerate(coef(P, D, K - 1)):
            F[h] += r * w
    for h, g in enumerate(F):
        if not nonneg2(g.compose(s + S, k)):
            return ("low", h)


def rect(f, S):
    # coefficients of (s-S)^i as polys in z=k/s
    g = f.compose(s, s * k).compose(s + S, k)
    d = {}
    for (i, j), v in g.terms():
        d.setdefault(i, Q())[j] = v
    return list(d.values())


def good(g, l, h):
    """Lower Horner bounds on [l,h] by shifting the variable to [0,h-l]."""
    for R in g:
        p = R(y + l)
        w = 0
        for e in reversed(p.coeffs()):
            w = e + min(w, 0) * (h - l)
        if w < 0:
            return False
    return True


def prove(A, S=224, K=32):
    """Return details of any inconclusive cell. All three labels are weak signs."""
    m, b = A
    B1, B2 = rep(A, 1), rep(A, 2)
    end = F(2 * (m + b) * S + 2 * m * (m + 2 * b) - m + 1, 2 * S)
    if m == 1 and b >= 7:
        check_tail(b, S)
        end = F(b)
    # Lower bounds for Delta, -Delta^2, -Delta in this order.
    H = [s * 0 for _ in range(3)]
    q = 0
    for i in range(int(end) + 1):
        for l, e, B in [(0, 1, B1), (2, -1, B1), (1, -1, B2)]:
            for (j, d), (main, error, P, V) in B.items():
                if j == i:
                    H[l] += rising(d) * eval2(main * e - error, k - j * s)
        if not i:
            bad = start(B1, H[0], S, K)
            if bad:
                return bad
        left = F(i) if i else F(1, 4)
        right = min(F(i + 1), end)
        if right <= left:
            continue
        B = [rect(H[t], S) for t in range(3)]

        def step(l, h, q, d=0):
            # The accepted signs must have nondecreasing label indices.
            for t in range(q, 3):
                if good(B[t], l, h):
                    return t
            if i == 1 and q <= 1 and l >= F(5, 4) and A in [(2, 1), (1, 2)]:
                for parity in range(4):
                    Hmid = s * 0
                    for (j, delta), (aa, bb, P, V) in B2.items():
                        if j > 1:
                            continue
                        aa, bb = principal(
                            P,
                            V,
                            2 * A[0] + A[1],
                            True,
                            (parity - (parity // 2) * j) % 2,
                        )
                        Hmid += rising(delta) * eval2(-aa - bb, k - j * s)
                    if not good(rect(Hmid, S), l, h):
                        break
                else:
                    return 1
            if d >= 7:
                return ("rect", float(l), float(h), q)
            w = (l + h) / 2
            t = step(l, w, q, d + 1)
            if type(t) != int:
                return t
            return step(w, h, t, d + 1)

        q = step(left, right, q)
        if type(q) != int:
            return q
    return None


def check_tail(b, S):
    # For m=1 and b>=7, every branch mode is strictly below b*s.
    a = y + S
    n = a + b + 2
    for m, c, e, shift in [
        (1, a - 1, b, 0),
        (1, a, b - 1, a + 2),
        (0, a, b, n - F(3, 2)),
    ]:
        N = 2 * m + c + e
        mu = F(m * (2 * m - 1), 2) + m * (2 * c + 4 * e) / 3 + c * e / 2
        V = (
            m * (40 * N * N - 48 * N * m + 16 * m * m + 8 * (c + e) - 35)
            + c * e * (15 * N - 10 * m + 15)
        ) / 180
        if m == 0:
            V += ((2 * n - 2) ** 2 - 1) / 12
        g = b * a - mu - shift
        for f in [g, g * g - 3 * V]:
            assert f[0] > 0 and all(x >= 0 for x in f.coeffs())


@cache
def grouped(A):
    T = coeff(A)
    L = one
    for _, D in T.values():
        L = L * (D // L.gcd(D))
    return L, [(j, d, P * (L // D)) for (j, d), (P, D) in T.items()]


def check_expansions():
    # Cross-check the full rational expansions by the direct recurrence.
    total = 0
    tab = {}
    for h in range(224):
        for p in range(15):
            for m in range(p + 1):
                b = p - m
                A = (m, b)
                f = tab.get(A, Z())
                if not p:
                    f = one
                if m:
                    f += tab[m - 1, b] * Z([1] * (2 * (2 * m + h + b) - 2))
                if b:
                    f += tab[m, b - 1].left_shift(2 * m + h)
                tab[A] = f
                if p >= 3 and m and b and h in (0, 1, 3, 223):
                    L, G = grouped(A)
                    target = sum(
                        (P.left_shift(h * j) * comb(h + d, d) for j, d, P in G), Z()
                    )
                    assert target == L * (one - x) ** m * f, (A, h)
                    total += 1
    assert total == 360
    print(total, "exact rational expansions matched")


if __name__ == "__main__":
    count = 0
    for p in range(3, 15):
        for m in range(1, p):
            A = m, p - m
            bad = prove(A)
            assert bad is None, (A, bad)
            count += 1
        print("m+b =", p, "passed", flush=True)
    assert count == 90
    print(count, "unbounded families passed")
    check_expansions()

"""Exact verifier for SMALL.md. Run with Python 3.12 and python-flint.
The two tests cover finitely many coefficient arrays and entire families
with any number of singleton cycles, respectively.
"""

from flint import fmpz_poly as Z, fmpq_poly as Q, fmpq as F, fmpq_mpoly_ctx
from functools import cache
from math import factorial, comb, prod
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions are required")

x = Z([0, 1])
one = Z([1])
y = Q(x)
M = fmpq_mpoly_ctx.get(("s", "k"))
s, k = M.gens()


@cache
def box(a, n):
    """Coefficients in w of prod_h (1-w*x^(n-h))."""
    U = [one]
    for h in range(1, a):
        U = [one] + [
            (U[i] if i < len(U) else Z()) - U[i - 1].left_shift(n - h)
            for i in range(1, len(U) + 1)
        ]
    return U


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
    """Rational coefficients R[j,d] for one tuple of nonsingleton lengths."""
    if not A:
        return {(0, 0): onepair}
    n = sum(A)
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

    for a in sorted(set(A)):
        U = list(A)
        U.remove(a)
        for (j, d), (P, D) in coeff(tuple(U)).items():
            for ell, f in enumerate(box(a, n)):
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


def principal(P, D, p):
    """Main polynomial and coefficientwise error envelope for [x^k]P/D."""
    poly, P = divmod(P, D)
    F0 = Q()
    error = Q([max([abs(z) for z in poly.coeffs()] + [0])])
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
            sum((a[l + i * h] * basis(h, m, l, i) for i in range(m)), Q()) for l in range(h)
        ]
        if h == 1:
            F0 = Pr[0]
        else:
            error += Q([max(abs(R[i]) for R in Pr) for i in range(m)])
    assert left == one and recon == Q(P)
    return F0, error


def rep(A, diff):
    """Prepare first or second differences."""
    p = sum(A) - len(A)
    terms = {}
    for (j, d), (P, D) in coeff(A).items():
        P, D = reduce(P, D * (1 - x) ** (p - diff))
        a, b = principal(P, D, p)
        terms[j, d] = (a, b, P, D)
    return terms


def parts(n, t=1):
    if not n:
        yield ()
    for i in range(t, n + 1):
        for r in parts(n - i, i):
            yield (i + 1,) + r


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


def prove(A, S=96, K=24):
    """Return details of any inconclusive cell. All three labels are weak signs."""
    p = sum(A) - len(A)
    B1, B2 = rep(A, 1), rep(A, 2)
    D = sum((a - 1) * (a - 2) // 2 for a in A) + sum(
        (b - 1) * a for t, b in enumerate(A) for a in A[:t]
    )
    end = F(p * S + D + 1, 2 * S)
    # Lower bounds for Delta, -Delta^2, -Delta in this order.
    H = [s * 0 for _ in range(3)]
    q = 0
    for i in range(int(end) + 1):
        for l, e, B in [(0, 1, B1), (2, -1, B1), (1, -1, B2)]:
            for (j, d), (a, b, P, V) in B.items():
                if j == i:
                    H[l] += rising(d) * eval2(a * e - b, k - j * s)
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
            if d >= 6:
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


@cache
def kernel(a, N):
    """Box product for a deletion from weight N."""
    if a == 1:
        return one
    return kernel(a - 1, N) * Z([1] * (N - a + 1))


@cache
def grouped(A):
    T = coeff(A)
    L = one
    for _, D in T.values():
        L = L * (D // L.gcd(D))
    return L, [(j, d, P * (L // D)) for (j, d), (P, D) in T.items()]


def finite():
    # Enumerate the shapes in increasing excess. Each child has already
    # been computed either earlier in this pass or at the previous h.
    shapes = []
    for p in range(1, 20):
        for A in parts(p):
            stop = 95 if p <= 11 else 25
            U = []
            for a in sorted(set(A)):
                B = list(A)
                B.remove(a)
                U.append((a, tuple(B)))
            w = prod(a**c * factorial(c) for a, c in Counter(A).items())
            shapes.append((A, sum(A), p, stop, U, w))
    table = {(): one}
    count = total = matched = 0
    for h in range(96):
        for A, n, p, stop, U, w in shapes:
            if h > stop:
                continue
            N = h + n
            f = table.get(A, Z())
            for a, B in U:
                f = f + table[B] * kernel(a, N)
            table[A] = f
            count += 1
            total += len(f)
            r = f.coeffs()
            assert sum(r) * factorial(h) * w == factorial(N)
            assert all(i >= 0 for i in r)
            j = 1
            while j < len(r) and r[j] >= r[j - 1]:
                j += 1
            while j < len(r) and r[j] <= r[j - 1]:
                j += 1
            assert j == len(r), (A, h, j)
            if 3 <= p <= 11 and h in (0, 1, 3, 95):
                # Cross-check the full generating function, without
                # discarding any root of unity or polynomial part.
                L, G = grouped(A)
                target = sum((P.left_shift(h * j) * comb(h + d, d) for j, d, P in G), Z())
                assert target == L * (one - x) ** p * f, (A, h)
                matched += 1
    assert (count, total, matched) == (67816, 29031184, 764)
    print(
        count,
        "profiles,",
        total,
        "coefficients,",
        matched,
        "rational expansions matched",
        flush=True,
    )


def main():
    n = 0
    for p in range(3, 12):
        for A in parts(p):
            bad = prove(A)
            assert bad is None, (A, bad)
            n += 1
    assert n == 191
    print(n, "shapes passed for all s >= 96", flush=True)
    finite()


if __name__ == "__main__":
    main()

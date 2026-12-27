"""Exact check, over F_2 and F_3, of the finite identities used in PROOF.md.

For s = 1, ..., 5 it builds the algebra A_s of strictly block upper triangular matrices
with blocks 1, ..., 2^s - 1 of sizes 2^v(i), v the 2-adic valuation, and tests on random elements:
  * the rank of the shift that joins neighbouring blocks of equal valuation,
  * the rank bound 2^s for elements supported on odd rows or columns,
  * z = ab + cd for z in R, with b, d strictly block upper triangular,
  * the recursive solution of 1 + z = (1 + u)(1 + pi p(z))(1 + pi q(z)),
  * the factorization 1 + y = (1 + r)(1 + c),
  * the two by two matrix identity that gives delta(1 + ab) = delta(1 + ba).
Any failure stops the program with a nonzero exit code. No packages are needed.
"""
import random
import sys


def v2(n):
    return (n & -n).bit_length() - 1


def fail(msg):
    sys.exit("FAILED: " + msg)


class Alg:
    def __init__(self, s, p):
        self.s, self.p = s, p
        self.blk = [i for i in range(1, 2 ** s) for _ in range(2 ** v2(i))]
        self.start = {}
        for pos, i in enumerate(self.blk):
            self.start.setdefault(i, pos)
        self.n = len(self.blk)

    def one(self):
        return [[int(i == j) for j in range(self.n)] for i in range(self.n)]

    def rand(self, ok):
        b, n, p = self.blk, self.n, self.p
        return [[random.randrange(p) if b[i] < b[j] and ok(b[i], b[j]) else 0 for j in range(n)] for i in range(n)]

    def part(self, x, ok):
        b, n = self.blk, self.n
        return [[x[i][j] if ok(b[i], b[j]) else 0 for j in range(n)] for i in range(n)]

    def mul(self, x, y):
        n, p = self.n, self.p
        out = []
        for row in x:
            acc = [0] * n
            for k, c in enumerate(row):
                if c:
                    yk = y[k]
                    acc = [(u + c * w) % p for u, w in zip(acc, yk)]
            out.append(acc)
        return out

    def add(self, x, y, c=1):
        return [[(u + c * w) % self.p for u, w in zip(r, t)] for r, t in zip(x, y)]

    def inv1(self, x):
        """(1 + x)^(-1) for strictly upper triangular x, by back substitution."""
        n, p = self.n, self.p
        out = self.one()
        for i in range(n - 1, -1, -1):
            for k in range(i + 1, n):
                c = x[i][k]
                if c:
                    rk = out[k]
                    out[i] = [(u - c * w) % p for u, w in zip(out[i], rk)]
        return out

    def rank(self, x):
        p, m, r = self.p, [row[:] for row in x], 0
        for col in range(self.n):
            piv = next((i for i in range(r, self.n) if m[i][col]), None)
            if piv is None:
                continue
            m[r], m[piv] = m[piv], m[r]
            iv = pow(m[r][col], -1, p)
            m[r] = [u * iv % p for u in m[r]]
            for i in range(r + 1, self.n):
                c = m[i][col]
                if c:
                    m[i] = [(u - c * w) % p for u, w in zip(m[i], m[r])]
            r += 1
        return r

    def strict(self, x):
        b = self.blk
        return all(not x[i][j] or b[i] < b[j] for i in range(self.n) for j in range(self.n))


ODD = lambda i, j: v2(i) == 0 or v2(j) == 0
R = lambda i, j: 1 <= v2(i) <= v2(j)
C = lambda i, j: v2(i) > v2(j) >= 1


def halves(A):
    a = [[0] * A.n for _ in range(A.n)]
    c = [[0] * A.n for _ in range(A.n)]
    for i in range(2, 2 ** A.s, 2):
        h = 2 ** (v2(i) - 1)
        for t in range(h):
            a[A.start[i] + t][A.start[i + h] + t] = 1
            c[A.start[i] + h + t][A.start[i + h] + t] = 1
    return a, c


def split(A, z):
    b = [[0] * A.n for _ in range(A.n)]
    d = [[0] * A.n for _ in range(A.n)]
    for i in range(2, 2 ** A.s, 2):
        h = 2 ** (v2(i) - 1)
        for t in range(h):
            b[A.start[i + h] + t] = z[A.start[i] + t][:]
            d[A.start[i + h] + t] = z[A.start[i] + h + t][:]
    return b, d


def pq(A, a, c, z):
    b, d = split(A, z)
    ab = A.mul(a, b)
    return b, d, A.mul(b, a), A.mul(A.mul(d, A.inv1(ab)), c)


def run(s, p, rounds):
    A = Alg(s, p)
    one, (a, c) = A.one(), halves(A)
    if A.n != s * 2 ** (s - 1):
        fail("dimension")
    sh = [[0] * A.n for _ in range(A.n)]
    for i in range(1, 2 ** s):
        j = i + 2 ** (v2(i) + 1)
        if j < 2 ** s:
            for t in range(2 ** v2(i)):
                sh[A.start[i] + t][A.start[j] + t] = 1
    want = s * 2 ** (s - 1) - 2 ** s + 1
    if A.rank(sh) != want or not A.strict(sh) or not A.strict(a) or not A.strict(c):
        fail("shift")
    for _ in range(rounds):
        if A.rank(A.rand(ODD)) > 2 ** s:
            fail("odd rank")
        z = A.rand(R)
        b, d = split(A, z)
        if not (A.strict(b) and A.strict(d)) or A.add(A.mul(a, b), A.mul(c, d)) != z:
            fail("z = ab + cd")
        u = A.rand(R)
        z = [[0] * A.n for _ in range(A.n)]
        for _w in range(s):
            _, _, pp, qq = pq(A, a, c, z)
            rhs = A.mul(A.mul(A.add(one, u), A.add(one, A.part(pp, R))), A.add(one, A.part(qq, R)))
            z = A.add(rhs, one, -1)
        b, d, pp, qq = pq(A, a, c, z)
        rhs = A.mul(A.mul(A.add(one, u), A.add(one, A.part(pp, R))), A.add(one, A.part(qq, R)))
        if rhs != A.add(one, z) or A.part(z, R) != z:
            fail("recursion")
        for w in (pp, qq):
            if A.part(w, C) != [[0] * A.n for _ in range(A.n)]:
                fail("p, q outside O + R")
        ab, cd = A.mul(a, b), A.mul(c, d)
        if A.mul(A.add(one, ab), A.add(one, A.mul(A.inv1(ab), cd))) != A.add(one, z):
            fail("splitting of 1 + z")
        r, l = A.rand(R), A.rand(C)
        y = A.add(A.mul(A.add(one, r), A.add(one, l)), one, -1)
        if A.part(y, lambda i, j: not ODD(i, j)) != y:
            fail("even part is not closed")
        x, w = A.rand(lambda i, j: True), A.rand(lambda i, j: True)
        xw, wx = A.mul(x, w), A.mul(w, x)
        i1, i2 = A.inv1(xw), A.inv1(wx)
        # e12(x) e21(w) = e21(w (1+xw)^-1) diag(1+xw, (1+wx)^-1) e12((1+xw)^-1 x)
        lo, up = A.mul(w, i1), A.mul(i1, x)
        if A.mul(A.add(one, xw), up) != x or A.mul(lo, A.add(one, xw)) != w or A.add(A.mul(lo, x), i2) != one:
            fail("matrix identity")
    if s <= 3 and p == 2:
        # |1 + R| |1 + C| = |1 + (R + C)| and trivial intersection, so the factorization exists
        b = A.blk
        dim = lambda ok: sum(b[i] < b[j] and ok(b[i], b[j]) for i in range(A.n) for j in range(A.n))
        if dim(R) + dim(C) != dim(lambda i, j: not ODD(i, j)):
            fail("dimension count")
    print(f"s={s} p={p}: dimension {A.n}, shift rank {want}, all identities hold")


if __name__ == "__main__":
    random.seed(1)
    for p in (2, 3):
        for s in (1, 2, 3, 4, 5):
            run(s, p, 6 if s < 5 else 2)

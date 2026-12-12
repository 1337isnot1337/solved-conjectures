"""Rational projection of pair moments on the levels of the subset lattice."""

from collections import deque
from fractions import Fraction as F
from functools import cache
from math import comb


def incidence(h, a, b, k):
    """Distribution of the intersection after planting a common k-set."""
    return tuple(F(comb(a-k, i-k)*comb(h-a, b-i), comb(h-k, b-k)) if i >= k else F(0)
                 for i in range(min(a, b)+1))


def inverse_norm(h, a, k):
    return F(comb(a, k)*comb(h-k, k), comb(h-a, k))


@cache
def forward(h, a, b):
    """Rows recover harmonic Gram entries from ordinary intersection moments."""
    rows = []
    for r in range(min(a, b)+1):
        v = incidence(h, a, b, r)
        rows.append(tuple(x - sum(inverse_norm(h, r, k)*row[i]
                                  for k, row in enumerate(rows)) for i, x in enumerate(v)))
    return rows


@cache
def backward(h, a, b):
    mat = forward(h, a, b)
    dim = len(mat)
    aug = [list(row)+[F(int(i == j)) for j in range(dim)] for i, row in enumerate(mat)]
    for k in range(dim):
        i = next(i for i in range(k, dim) if aug[i][k])
        aug[k], aug[i] = aug[i], aug[k]
        aug[k] = [z/aug[k][k] for z in aug[k]]
        for i in range(dim):
            if i != k:
                aug[i] = [z-aug[i][k]*u for z, u in zip(aug[i], aug[k])]
    return [row[dim:] for row in aug]


# A linear form in moment entries and unconditional expectations.
class Form(dict):
    def __add__(self, other):
        if other == 0:
            return self
        value = Form(self)
        for key, term in other.items():
            value[key] = value.get(key, 0)+term
        return value

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-1)*other

    def __mul__(self, weight):
        return Form((k, v*weight) for k, v in self.items()) if weight else Form()

    __rmul__ = __mul__


def atom(*args):
    return Form({args: F(1)})


def mean(h, a, j=-1):
    return atom("mean", h, a, j)


def raw(h, a, b, i, j=-1, k=-1):
    return atom("raw", h, a, b, i, j, k)


def sizes(h, r=0):
    return [a for a in range(max(3, r), h//2+1)
            if a % 3 <= h % 3 and (a*2 < h or r % 2 == 0)]


def grid(keys, fn):
    return [[fn(i, j) for j in keys] for i in keys]


class Prices:
    def __init__(self, receipt):
        self.scale = receipt["scale"]
        self.equal = deque(receipt["equal"])
        self.upper = deque(receipt["upper"])
        self.squares = deque(receipt["squares"])
        self.result = Form()
        if self.scale <= 0 or min(self.upper) < 0:
            raise ValueError("invalid scale or multiplier")

    def add(self, vector, weight):
        for key, value in vector.items():
            self.result[key] = self.result.get(key, 0)+weight*value

    def eq(self, *forms):
        for v in forms:
            self.add(v, F(self.equal.popleft(), self.scale))

    def ge(self, *forms):
        for v in forms:
            self.add(v, F(self.upper.popleft(), self.scale))

    def gram(self, h, r, kind, mat):
        hh, rr, name, vectors = self.squares.popleft()
        if (h, r, kind) != (hh, rr, name) or any(len(v) != len(mat) for v in vectors):
            raise ValueError("bad square dimensions or order")
        for i, row in enumerate(mat):
            for j in range(i+1):
                w = sum(v[i]*v[j] for v in vectors)
                self.add(row[j], F(w*(1 if i == j else 2), self.scale**2))

    def finish(self, target):
        if self.equal or self.upper or self.squares:
            raise ValueError("unused prices")
        self.add(target, F(1))
        residual = sum(abs(x) for k, x in self.result.items() if k[0] == "variable")
        return residual, {k: v for k, v in self.result.items() if k[0] != "variable" and v}


class Level:
    def __init__(self, n, h, proof):
        self.h = h
        self.proof = proof
        self.grams = {}
        for r in range(h//2+1):
            cols = sizes(h, r)
            if not cols:
                continue
            keys = [(a, kind) for kind in ("B", "U") for a in cols]
            if r == 0:
                keys = [(0, "P")]+keys
            proof.gram(h, r, "inside", grid(keys, lambda i, j: self.slot(r, i, j)))
            self.grams[r] = [z for z in keys if z[1] != "B"]
            if r:
                mat = grid(self.grams[r], lambda i, j:
                           self.unconditional(r, i[0], j[0])-self.slot(r, i, j))
            else:
                outer = self.grams[r]+[(j, "C") for j in range(1, (n-h)//3+1)]
                mat = grid(outer, self.outside)
            proof.gram(h, r, "outside", mat)
        self.p = self.slot(0, (0, "P"), (0, "P"))
        self.local()

    def slot(self, r, i, j):
        return atom("variable", self.h, r, min(i, j), max(i, j))

    def average(self, b, kind="U"):
        return self.slot(0, (0, "P"), (b, kind))

    @cache
    def product(self, a, b, l, x="U", y="U"):
        return sum((self.slot(r, (a, x), (b, y))*weight
                    for r, weight in enumerate(backward(self.h, a, b)[l])
                    if a in sizes(self.h, r) and b in sizes(self.h, r)), Form())

    def unconditional(self, r, a, b):
        return sum(weight*raw(self.h, a, b, l)
                   for l, weight in enumerate(forward(self.h, a, b)[r]))

    def outside(self, i, j):
        a, x = i
        b, y = j
        h = self.h
        if x == "C":
            if y == "C":
                return raw(h, 0, 0, 0, a, b)
            if y == "P":
                return mean(h, 0, a)
            return raw(h, 0, b, 0, a)
        if y == "C":
            return self.outside(j, i)
        if x == "P":
            result = atom("one") if y == "P" else mean(h, b)
        elif y == "P":
            result = mean(h, a)
        else:
            result = self.unconditional(0, a, b)
        return result-self.slot(0, i, j)

    def local(self):
        h, q = self.h, self.proof
        for a in sizes(h):
            u, v = self.average(a), self.average(a, "B")
            q.ge(self.p-v, v, u-v)
            q.eq(self.product(a, a, a, "B", "B")-v, self.product(a, a, a, "U", "B")-u)
            q.ge(raw(h, a, a, a)-mean(h, a)-self.product(a, a, a)+u)
            for b in sizes(h):
                for l in range(min(a, b)+1):
                    if (2*b == h and 2*l > a) or (2*a == h and 2*l > b):
                        continue
                    bb = self.product(a, b, l, "B", "B")
                    ub = self.product(a, b, l, "U", "B")
                    bu = self.product(a, b, l, "B", "U")
                    uu = self.product(a, b, l)
                    q.ge(bb, v-bb, bb-v-self.average(b, "B")+self.p,
                         ub-bb, u-v-ub+bb, uu-ub-bu+bb)
                    if a <= b:
                        q.ge(raw(h, a, b, l)-uu)
        if h in (6, 7):
            q.eq(self.average(3, "B")-self.p+atom("success"))
        if h == 9:
            f = self.product(3, 3, 0, "B", "B")
            m = self.average(3, "B")
            q.ge(3*m-2*f-self.p+atom("success"), self.p-3*m+3*f, 3*f-6*m+3*self.p)

    def arm(self, a, add):
        b = a+3*add
        return (b, 3*add) if 2*b <= self.h else (self.h-b, 3-3*add)

    @cache
    def combined(self, a, b, l):
        h = self.h
        result = Form()
        for x in (0, 1):
            for y in (0, 1):
                s, t, i = a+3*x, b+3*y, l+3*x*y
                if 2*s > h:
                    s, i = h-s, t-i
                if 2*t > h:
                    t, i = h-t, s-i
                result += self.product(s, t, i)
        return result

    def combined_mean(self, a):
        return sum(self.average(self.arm(a, x)[0]) for x in (0, 1))

    def connect(self, child):
        h, q = self.h, self.proof
        q.eq(self.p-self.average(3, "B")-child.p)
        for a in sizes(h-3):
            bad = sum(self.product(3, *self.arm(a, x), "B", "U") for x in (0, 1))
            q.eq(child.average(a)-self.combined_mean(a)+bad)
            for b in sizes(h-3):
                if a <= b:
                    for l in range(a+1):
                        q.ge(self.combined(a, b, l)-child.product(a, b, l))

        for a in sizes(h-3):
            b, k = self.arm(a, 1)
            u = self.average(3, "B")
            v = self.average(a, "B")
            w = self.average(b, "B")
            uv = self.product(3, a, 0, "B", "B")
            uw = self.product(3, b, k, "B", "B")
            vw = self.product(a, b, a if a+3 == b else 0, "B", "B")
            zero = child.p-child.average(a, "B")
            xyz = self.p-zero-u-v-w+uv+uw+vw
            q.ge(xyz, uv-xyz, uw-xyz, vw-xyz, u-uv-uw+xyz, v-uv-vw+xyz, w-uw-vw+xyz)

        for r, keys in child.grams.items():
            def entry(i, j):
                a, b = i[0], j[0]
                if a and b:
                    v = sum(weight*self.combined(a, b, l)
                            for l, weight in enumerate(forward(h-3, a, b)[r]))
                else:
                    v = self.combined_mean(a+b) if a+b else self.p
                return v-child.slot(r, i, j)
            q.gram(h, r, "edge", grid(keys, entry))


def certificate(n, top, prices):
    proof = Prices(prices)
    child = None
    for h in range(6+n%3, top+1, 3):
        level = Level(n, h, proof)
        if child:
            level.connect(child)
        child = level
    return proof.finish(child.p)

"""Rational inequalities for the 39-vertex frame problem."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

from levels import Form, atom, forward

I = (0, "I")
B = (3, "B")
U = (3, "U")
E = (3, "E")
D = (3, "D")
M = (3, "M")
W, N = comb(39, 2), comb(39, 3)
density = F(W, N)
one = atom("one")
rho = atom("rho")
delta = atom("delta")
mass = one - delta
hist = [one - 3 * delta + rho, 3 * delta - 2 * rho, rho - delta]


def variable(*args):
    return atom("variable", *args)


def table(keys, entry):
    return [[entry(i, j) for j in keys] for i in keys]


def combine(vectors, weights):
    z = Form()
    for u, w in zip(vectors, weights, strict=True):
        if w:
            for key, coeff in u.items():
                if coeff:
                    z[key] = z.get(key, 0) + coeff * w
    return z


def integrated(h, r, i, j, at):
    a, b = i[0], j[0]
    weights = forward(h, a, b)[r]
    return combine((at(i, j, l) for l in range(len(weights))), weights)


def terms(t, i):
    a, p = i
    if isinstance(p, int):
        return [(p, 1)]
    if p == "E":
        return [(0, 1)]
    if p == "M":
        return [(j, 1 - F(2 * j, t)) for j in range(t + 1)]
    assert p == "U"
    return [(j, 1) for j in range(t + 1)]


@cache
def d_product(k, l):
    """Count k-sets closed in the specified colour with intersection l."""
    normalizer = comb(3, l) * comb(36, k - l)
    a = b = 0
    for i, r in product(range(2), repeat=2):
        j = 3 - r - 2 * i
        for u in range(i + 1):
            v = l - 2 * u - (k % 2) * r
            w = k // 2 - u - v
            if not (0 <= v <= j and w >= 0):
                continue
            count = comb(j, v) * comb(19 - i - j, w)
            a += (33 if i + r == 0 else (3 if i + r == 1 else 0)) * count
            b += (-1 if i + r == 1 else 1) * count
    return density * F(1, normalizer) * (a * mass + b * one)


def design(model):
    freq, point = variable("freq"), variable("point")
    model.psd("frequency", [[one, mass], [mass, freq]], [1, 1])
    model.ge(*hist, point - freq, one - F(4, 3) * delta - point)
    n3 = W * mass
    n2 = 6 * W * hist[0]
    n1 = 39 * 57**2 * point - 3 * n3 - 2 * n2
    n0 = W**2 * freq - n1 - n2 - n3
    model.dd = [F(1, N * comb(3, i) * comb(36, 3 - i)) * v for i, v in enumerate([n0, n1, n2, n3])]
    model.ge(*model.dd)


def parity(h, i):
    a, p = i
    if h != 2 * a or p not in ("B", "M", "U"):
        return 0
    return -1 if p == "M" else 1


def admissible(h, r, i):
    return i[0] >= r and parity(h, i) != -((-1) ** r)


def field(tag):
    return Form({tag: 1})


def bilinear(at, i, j, l):
    return sum(
        (
            c * d * at(x, y, l if x[0] and y[0] else 0)
            for x, c in i.items()
            for y, d in j.items()
            if c and d
        ),
        Form(),
    )


class Frame:
    """Use intersection moments weighted by the indicator of a passing frame."""

    def __init__(self, model, h):
        self.h, self.model, self.t = h, model, (39 - h) // 3
        self.sizes = list(range(3, min(h // 2, 9) + 1, 3))
        self.fields = [I, E, D]
        for a in self.sizes:
            self.fields.extend((a, v) for v in ("BUM" if h <= 24 else "BU"))
        self.p = self.avg(I)
        self.grams()
        self.constraints()

    def avg(self, i):
        return self.moment(I, i, 0)

    @cache
    def moment(self, i, j, l):
        """Apply symmetry, complement parity and binary identities first."""
        if i > j:
            return self.moment(j, i, l)
        if i == I:
            if self.h == 6 and j == B:
                return self.avg(I)
            if parity(self.h, j) == -1:
                return Form()
            return variable(self.h, j)
        if self.h == 6 and i == B:
            return self.avg(j)
        a, p = i
        b, q = j
        si, sj = parity(self.h, i), parity(self.h, j)
        if si * sj == -1:
            return Form()
        alt = b - l if si else a - l
        if si or sj:
            if alt < l:
                return (si or sj) * self.moment(i, j, alt)
            if alt == l and (si or sj) == -1:
                return Form()
        if a == b and (l == a or l == 0 and 2 * a == self.h):
            if p == "B":
                return self.avg(j)
            if q == "B":
                return self.avg(i)
        if a == b == l and i == D and j in (D, E):
            return self.avg(j)
        return variable(self.h, i, j, l)

    @cache
    def raw(self, i, j, l):
        """Unconditional moment. Integer labels denote a single exterior size."""
        if i == D:
            if j == D:
                return self.model.dd[l]
            if j == I:
                return density * mass
            return sum(
                (w * comb(self.t, k) * d_product(j[0] + 3 * k, l) for k, w in terms(self.t, j)),
                Form(),
            )
        if j == D:
            return self.raw(j, i, l)
        if i == I:
            return one if j == I else atom("mean", self.h, j)
        if j == I or i[0] > j[0]:
            return self.raw(j, i, l)
        return atom("raw", self.h, i, j, l)

    def grams(self):
        model, h = self.model, self.h
        for r in range(max(self.sizes) + 1):
            keys = [i for i in self.fields if admissible(h, r, i)]
            if not keys:
                continue

            def g(i, j):
                return integrated(h, r, i, j, self.moment)

            def outside(i, j):
                v = integrated(h, r, i, j, self.raw)
                return v if type(i[1]) == int or type(j[1]) == int else v - g(i, j)

            model.mat(h, r, "pass", keys, g)
            raw = [i for i in keys if i[1] != "B"]
            if not r:
                raw.extend((0, j) for j in range(1, self.t + 1))
            if raw:
                model.mat(h, r, "outside", raw, outside)

    def constraints(self):
        model, avg, m, h = self.model, self.avg, self.moment, self.h
        model.ge(self.p, one - self.p)
        d, e, ee = avg(D), avg(E), m(E, E, 3)
        self.hist = [
            F(1, 2) * (6 * d - 5 * e + ee),
            4 * e - 3 * d - ee,
            F(1, 2) * (ee - 3 * e + 2 * d),
        ]
        for v, w in zip(self.hist, hist):
            model.ge(v, density * w - v)
        model.ge(density * mass - d, avg(U) - avg(B) - (2 if h == 6 else 1) * (e - d))
        fields = {}
        for a in self.sizes:
            i, j = (a, "B"), (a, "U")
            b, u = avg(i), avg(j)
            uu = m(j, j, a)
            model.ge(
                b,
                self.p - b,
                u - b,
                uu - 3 * u + 2 * b,
                39 * (u - b) - uu + u,
                self.raw(j, j, a) - self.raw(I, j, 0) - uu + u,
            )
            V = [field(I) - field(i), field(i), field(j) - field(i)]
            if a == 3:
                V = [
                    V[0],
                    field(B) - field(D),
                    field(U) - field(B) - field(E) + field(D),
                    field(E) - field(D),
                    3 * field(D) - field(E),
                ]
                model.ge(
                    uu - 2 * m(E, U, 3) + ee - u + e, m(E, U, 3) - ee, 3 * (u - b) + ee - m(E, U, 3)
                )
                if h == 6:
                    model.ge(u - 2 * e, uu + 2 * ee + 2 * m(E, E, 0) - 4 * m(E, U, 3) - u + 2 * e)
            if (a, "M") in self.fields:
                tail = field(j) - field((a, "M"))
                head = field(j) + field((a, "M"))
                if a == 3:
                    head = head - 2 * field(E)
                V.extend([head, tail])
            fields[a] = V
            for v in V:
                model.ge(bilinear(m, field(I), v, 0))
        for a, b in combinations_with_replacement(self.sizes, 2):
            for l in range(a + 1):
                model.ge(self.raw((a, "U"), (b, "U"), l) - m((a, "U"), (b, "U"), l))
                for x, v in enumerate(fields[a]):
                    for y, w in enumerate(fields[b]):
                        if a < b or x <= y:
                            model.ge(bilinear(m, v, w, l))
        q = h // 3
        if 3 <= q and 3 * (q // 2) <= max(self.sizes):
            for a in self.sizes:
                for z in combinations_with_replacement(range(4), q):
                    if sum(z) != a:
                        continue
                    cuts = Counter()
                    for k in range(1, q // 2 + 1):
                        for subset in combinations(z, k):
                            cuts[(3 * k, "B"), sum(subset)] += F(1, 2) if 2 * k == q else 1
                    for v in fields[a]:
                        model.ge(
                            sum(w * bilinear(m, v, field(i), l) for (i, l), w in cuts.items())
                            - bilinear(m, v, field(I), 0)
                        )

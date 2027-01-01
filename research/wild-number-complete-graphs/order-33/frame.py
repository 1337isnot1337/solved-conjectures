"""Frame constraints at order 33, adapted from ../order-39/frame.py.

Every passing moment includes the pass indicator. Retain the win
probability and a separate count R of distinct forbidden exterior triples.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

from levels import Form, atom, forward

R = (0, "R")
I = (0, "I")
B = (3, "B")
U = (3, "U")
E = (3, "E")
D = (3, "D")
M = (3, "M")
W, N = comb(33, 2), comb(33, 3)
density = F(W, N)
one = atom("one")
rho = atom("rho")
delta = atom("delta")
win = atom("winner")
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
    """Mean product of D with the labelled closure count on a k-set."""
    normalizer = comb(3, l) * comb(30, k - l)
    a = b = 0
    for i, r in product(range(2), repeat=2):
        j = 3 - r - 2 * i
        for u in range(i + 1):
            v = l - 2 * u - (k % 2) * r
            w = k // 2 - u - v
            if not (0 <= v <= j and w >= 0):
                continue
            count = comb(j, v) * comb(16 - i - j, w)
            a += (27 if i + r == 0 else (3 if i + r == 1 else 0)) * count
            b += (-1 if i + r == 1 else 1) * count
    return density * F(1, normalizer) * (a * mass + b * one)


def design(model):
    freq, point = variable("freq"), variable("point")
    model.psd("frequency", [[one, mass], [mass, freq]], [1, 1])
    model.ge(*hist, point - freq, one - F(4, 3) * delta - point)
    model.ge(31 * (mass + 2 * hist[0]) + 99 * freq - 192 * point)
    n3 = W * mass
    n2 = 6 * W * hist[0]
    n1 = 33 * 48**2 * point - 3 * n3 - 2 * n2
    n0 = W**2 * freq - n1 - n2 - n3
    model.dd = [F(1, N * comb(3, i) * comb(30, 3 - i)) * v for i, v in enumerate([n0, n1, n2, n3])]
    model.ge(*model.dd)


def degree_products(model):
    """Gram matrices of the mean normalized degree on a triple or a pair."""

    h1, h2, h3 = hist
    f, p = variable("freq"), variable("point")
    # Weighted projection on vertex scores
    model.ge(45 * (h1 + F(1, 2) * h2 + F(1, 3) * h3) + 99 * f - 144 * p)
    b = variable("double_degree")
    a = F(1, 2) * (3 * p - mass - b)
    c = F(1, 2) * (mass - p - b)
    model.ge(h1 - h2, a, b, c, h1 - a, h2 - b, h3 - c, a - b, h1 - h2 - a + b)

    def arr(name, prob, means, ss):
        K = [[prob[i] if i == j else 0 * one for j in range(3)] + [means[i]] for i in range(3)]
        model.psd(name, K + [means + [ss]], [1] * 4)

    arr("triple_degree", [h1, 2 * h2, 3 * h3], [a, 2 * b, 3 * c], F(1, 16) * (5 * p + 11 * f))
    arr("pair_degree", [h1 - h2, 3 * h2, 3 * h3], [a - b, 3 * b, 3 * c], F(1, 64) * (31 * p + 33 * f))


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
        self.h, self.model, self.t = h, model, (33 - h) // 3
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
            if parity(self.h, j) == -1:
                return Form()
            return variable(self.h, j)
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
        if i == R:
            if j == R:
                return self.t * (density * mass + (self.t - 1) * self.model.dd[0])
            if j == I:
                return self.t * density * mass
            if j == D:
                return self.t * self.model.dd[0]
            return sum(
                (
                    w * (k * comb(self.t, k) * d_product(j[0] + 3 * k, 3) if k else Form())
                    + w
                    * (
                        (self.t - k) * comb(self.t, k) * d_product(j[0] + 3 * k, 0)
                        if k < self.t
                        else Form()
                    )
                    for k, w in terms(self.t, j)
                ),
                Form(),
            )
        if j == R:
            return self.raw(R, i, l)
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
        if j == I or (i[0], str(i[1])) > (j[0], str(j[1])):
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
                return v if R in (i, j) or type(i[1]) == int or type(j[1]) == int else v - g(i, j)

            model.mat(h, r, "pass", keys, g)
            raw = [i for i in keys if i[1] != "B"]
            if not r:
                raw.append(R)
                raw.extend((0, j) for j in range(1, self.t + 1))
            if raw:
                model.mat(h, r, "outside", raw, outside)

    def constraints(self):
        model, avg, m, h = self.model, self.avg, self.moment, self.h
        model.ge(self.p, one - self.p)
        if h == 6:
            model.eq(self.p - avg(B) - win)
        # distinct bad exterior triples and exterior failures
        t = self.t
        c1 = (0, 1)

        def outside(i, j=I):
            v = self.raw(i, j, 0)
            return v if R in (i, j) or c1 in (i, j) else v - m(i, j, 0)

        c, c2 = outside(R), outside(R, R)
        model.ge(
            c2 - c,
            c - (one - self.p) + sum((self.raw(I, (0, j), 0) for j in range(2, t + 1)), Form()),
            one - self.p - c + F(1, 2) * (c2 - c),
        )
        for i in self.fields:
            if i[1] in ("B", "M"):
                continue
            x, y, z = outside(i), outside(R, i), outside(c1, i)
            model.ge(t * x - y, z - y, 3 * y - z)
            if t == 1:
                model.eq(x - y)
        d, e, ee = avg(D), avg(E), m(E, E, 3)
        # Every pair of points has three labels before support is taken.
        model.eq(m(E, E, 2) - 2 * m(E, D, 2) + m(D, D, 2))
        model.ge(3 * m(D, D, 2) - 2 * m(E, D, 2), 3 * e - ee - (h - 3) * m(E, E, 2))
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
                33 * (u - b) - uu + u,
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
                    for idx, v in enumerate(fields[a]):
                        # If A is a union of parts, its witness fields
                        # vanish on a winning subdivision.
                        bounds = [1, 1, 32, 2, 2, 66, 66] if a == 3 else [1, 1, 32, 66, 66]
                        cap = bounds[idx] if idx == 0 or any(y in (1, 2) for y in z) else 0
                        model.ge(
                            sum(w * bilinear(m, v, field(i), l) for (i, l), w in cuts.items())
                            - bilinear(m, v, field(I), 0)
                            + cap * win
                        )

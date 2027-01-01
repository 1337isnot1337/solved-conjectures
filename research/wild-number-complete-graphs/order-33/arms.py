"""Pass-weighted split products on the two sides of the nine-point hub."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement

from frame import B, D, E, I, M, U, Form, variable, field, win, integrated, bilinear

X, Y, V = (3, "X"), (3, "Y"), (3, "V")


def down9(frame, a, pair, mean):
    # Each h[i,l] samples a passing parent in this band and triples A,C,T;
    # T is disjoint from A and C, and |A meet C|=l. Integrand i(A) B(C) (1−B(T)).
    model = frame.model
    p, b, e, d, m, u = map(field, (I, B, E, D, M, U))

    def h0(i, l):
        t = field(i)
        m, g = mean(t), pair(b, t, 0)
        if l == 3:
            return m - g
        if a == 85:
            return (Form(), F(7, 15) * m - F(1, 3) * g, F(8, 15) * m - F(2, 3) * g)[l]
        if i == B and not l:
            return 3 * m - mean(p) - 2 * g + (0 if a else win)
        return variable("down9", a, i, l)

    def h(f, l):
        return sum((w * h0(i, l) for i, w in f.items() if w), Form())

    for i in (B, U, E, D, M):
        for l in range(4):
            k = i, l
            frame.down9[k] = frame.down9.get(k, Form()) + h0(i, l)
    if a == 85:
        return
    flags = (b - d, e - d, 3 * d - e, u - b - e + d, u - m, u + m - 2 * e)
    for g in flags:
        mu = mean(g)
        q0 = pair(b, g, 0)
        q = mu - q0
        for l in range(3):
            t = h(g, l)
            raw = pair(b, g, l)
            model.ge(t, raw - t, q - t, q0 - raw + t)
        model.ge(mu - 2 * h(g, 0))
        if a:
            model.ge(h(g, 1) + h(g, 2) - q)


def lift6(parent, arm):
    z = parent.down9
    for l in range(4):
        for i, j in ((B, X), (E, E), (D, D), (U, V)):
            parent.model.eq(arm(j, X, l) - z[i, l])
        # Child M = [8(M(A)−M(A^c))+U(A)−U(A^c)]/9.
        parent.model.eq(9 * arm(M, X, l) - 8 * (z[M, l] - z[M, 3 - l]) - z[U, l] + z[U, 3 - l])


def up9(frame, a, x, fields):
    # Keep the choice of exterior triple in the 12 to 9 split.
    # The defining band depends only on the unmarked nine-point child.
    model = frame.model
    ext = (X, Y, V)
    p, b, e, d, m, u, s, t, v = map(field, (I, B, E, D, M, U, X, Y, V))

    @cache
    def moment(i, j, l):
        if j not in ext and i not in ext:
            return x(i, j, l)
        if j not in ext or i in ext and j < i:
            return moment(j, i, l)
        if j == V and i not in ext:
            return F(1, 2) * (x(i, U, l) + x(i, M, l))
        return variable("up9", a, i, j, l)

    def pair(r, w, l=3):
        return bilinear(moment, r, w, l)

    def mean(r):
        return pair(p, r)

    for i in list(fields) + list(ext):
        for j in ext:
            if i in ext and i > j:
                continue
            if j == V and i not in ext:
                continue
            for l in range(min(3, i[0]) + 1):
                k = i, j, l
                frame.up9[k] = frame.up9.get(k, Form()) + moment(i, j, l)
    keys = list(fields) + list(ext)
    for l in range(4):
        model.mat(
            9, l, ("up9", a), [i for i in keys if i[0] >= l], lambda i, j: integrated(9, l, i, j, moment)
        )
    for r, w in ((s, v), (t, u - v)):
        model.eq(pair(r, r - p), pair(r, b - p), pair(w, r - p))
        model.ge(pair(w, w - p), pair(w, w - 3 * p) + 2 * mean(r), 33 * mean(w - r) - pair(w, w - p))
    model.eq(pair(d, s - p), pair(e, s - p), pair(s, t) - mean(s + t - b))
    model.ge(pair(27 * p - u, v - s - e + d), pair(27 * p - u, u - v - t))
    flags = [p - b, b - s, b - t, s + t - b, v - s - e + d, u - v - t, s - d, e - d, 3 * d - e]
    for l in range(4):
        for r, w in combinations_with_replacement(flags, 2):
            model.ge(pair(r, w, l))
    if a == 85:

        def inside(g):
            return 5 * pair(b, g, 0) - 2 * mean(g)

        for g in (s, t):
            model.eq(
                20 * pair(b, g, 0) + 90 * pair(b, g, 1) - 54 * mean(g),
                5 * pair(b, g, 0) + 9 * pair(b, g, 2) - 6 * mean(g),
            )
        for g in flags[1:]:
            model.ge(inside(g), mean(g) - inside(g))


def lift12(child, arm):
    for (i, j, l), sum9 in child.up9.items():
        child.model.eq(arm(i, j, l) - sum9)

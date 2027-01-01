"""Split a passing hub, extending the argument in ../order-39/split.py."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product

from levels import inverse_norm

from frame import (
    B,
    D,
    E,
    Form,
    I,
    M,
    U,
    admissible,
    bilinear,
    field,
    integrated,
    parity,
    table,
    variable,
)

from arms import X, Y, V, lift6, lift12
from masks import four_masks, five_masks


def split(parent, child):
    h, n, t = parent.h, child.h, parent.t
    model = parent.model
    m = parent.moment
    avg = parent.avg

    def side(a, p, x):
        f = 2 * (a + 3 * x) > h
        b = h - a - 3 * x if f else a + 3 * x
        return (b, p), x, f

    @cache
    def lift(i):
        # Each term records its parent field, inclusion of the new triple,
        # whether the complement was taken, and its coefficient.
        a, p = i
        if i in (X, Y, V):
            return [(*side(3, "U" if i == V else "B", int(i == Y)), 1)]
        if i in (I, E, D):
            return [(i, 0, False, 1)]
        parts = []
        for x in (0, 1):
            k, _, f = side(a, p, x)
            if k not in parent.fields:
                return []
            if p == "M":
                parts.extend(
                    [(k, x, f, F(-t if f else t, t + 1)), ((k[0], "U"), x, f, F(1 - 2 * x, t + 1))]
                )
            else:
                parts.append((k, x, f, 1))
        return parts

    def joint(i, j, l):
        result = Form()
        for u, x, f, v in lift(i):
            for w, y, g, z in lift(j):
                b = l + 3 * x * y
                if f:
                    b = j[0] + 3 * y - b
                if g:
                    b = u[0] - b
                result += v * z * m(u, w, b)
        return result

    def tagged(i, k):
        return sum((v * m(k, u, 3 * (1 - x if f else x)) for u, x, f, v in lift(i)), Form())

    model.eq(parent.p - avg(B) - child.p)
    for u, v in zip(parent.hist, child.hist):
        model.ge(u - v)
    base = [i for i in child.fields if i[1] != "B" and lift(i)]
    for i in base[1:]:
        model.eq(child.avg(i) - joint(i, I, 0) + tagged(i, B))
    for a in child.sizes:
        if not lift((a, "U")):
            continue
        j = (a, "B")
        k, _, f = side(a, "B", 1)
        u, v, w = avg(B), avg(j), avg(k)
        uv = m(B, j, 0)
        uw = m(B, k, 0 if f else 3)
        vw = m(j, k, 0 if f else a)
        hit = parent.p - child.p + child.avg(j) - u - v - w + uv + uw + vw
        model.ge(
            hit,
            uv - hit,
            uw - hit,
            vw - hit,
            u - uv - uw + hit,
            v - uv - vw + hit,
            w - uw - vw + hit,
        )

    extended = h <= 24
    extras = (X, Y, V) if extended else ()

    @cache
    def arm(i, j, l):
        # Average V over the distinguished exterior triple whenever possible.
        if i not in extras and j not in extras:
            return child.moment(i, j, l)
        if i in extras and j not in extras or i in extras and j in extras and i > j:
            return arm(j, i, l)
        if j == V and i not in extras and M in child.fields:
            return F(1, 2) * (child.moment(i, U, l) + child.moment(i, M, l))
        if parity(n, i):
            if 3 - l < l:
                return parity(n, i) * arm(i, j, 3 - l)
        return variable("arm", n, i, j, l)

    if h == 15:
        five_masks(parent, child, arm, X, Y)
    if h == 9:
        lift6(parent, arm)
    if h == 12:
        lift12(child, arm)
        four_masks(parent, child, arm, X, Y)

    @cache
    def lost(i, j, l):
        return joint(i, j, l) - arm(i, j, l)

    if extended:
        for i in (X, Y):
            model.eq(arm(I, i, 0) - joint(I, i, 0) + tagged(i, B))
        o, e, d, b, u, x, y, v = map(field, (I, E, D, B, U, X, Y, V))
        w = u - v

        def same(p, q):
            return bilinear(arm, p, q, 3)

        model.eq(
            same(x, x - o),
            same(y, y - o),
            same(x, b - o),
            same(y, b - o),
            same(d, x - o),
            same(e, x - o),
            same(v, x - o),
            same(w, y - o),
            same(x, y) - same(o, x + y - b),
        )
        model.ge(same((36 - n) * o - u, v - x - e + d), same((36 - n) * o - u, w - y))
        # When both arms carry witnesses the combined multiplicity is at most 33.
        both = x + y - b
        model.ge(
            33 * same(o, both) - same(x, w) - same(y, v),
            33 * same(x, w) - same(v, w),
            33 * same(y, v) - same(v, w),
            3 * same(y, d) - same(y, e),
            33 * same(o, x) - same(v, v) + 33 * same(v - x, o),
        )
        # The same integer inequalities apply to either group separately.
        for tag, part in ((x, v), (y, w)):
            model.ge(
                33 * same(part - tag, o) - same(part, part - o),
                same(part, part - 3 * o) + 2 * same(tag, o),
            )
        if n == 6:
            inv = {X: y, Y: x, V: w}
            for i in child.fields + list(extras):
                for j in extras:
                    for l in range(min(3, i[0]) + 1):
                        model.eq(arm(i, j, l) - bilinear(arm, field(i), inv[j], i[0] - l))
        for pair in (arm, lost):
            for r in (v, w, v - e):
                model.ge(bilinear(pair, r, r - o, 3))
        for pair, flags in ((arm, [o - b, b - x, b - y, x + y - b]), (lost, [o - x, x, y, o - y])):
            non = flags + [v - x - e + d, w - y, x - d, e - d, 3 * d - e]
            for l in range(4):
                for s, r in combinations_with_replacement(non, 2):
                    model.ge(bilinear(pair, s, r, l))

    for r in range(max(child.sizes) + 1):
        if extended and r <= 3:
            keys = [i for i in child.fields + list(extras) if admissible(n, r, i)]
            model.mat(n, r, "arms", keys, lambda i, j: integrated(n, r, i, j, arm))
        keys = [i for i in base + list(extras) if admissible(n, r, i)]
        if keys:
            mat = table(keys, lambda i, j: integrated(n, r, i, j, lost))
            mult = [inverse_norm(n, i[0], r) for i in keys]
            if not r:
                # These three fields at the split triple vanish on success.
                for k in (U, E, D):
                    extra = [tagged(i, k) for i in keys]
                    extra.extend(m(i, k, 3) for i in (U, E, D)[: len(mat) - len(keys)])
                    for row, value in zip(mat, extra, strict=True):
                        row.append(value)
                    mat.append(extra + [m(k, k, 3)])
                    mult.append(1)
            model.psd((n, r, "lost"), mat, mult)
        for i, j in combinations_with_replacement(base[1:], 2):
            if r > min(i[0], j[0]):
                continue

            def parts(k):
                a, p = k
                if p == "M":
                    return [field((a, "U")) + s * field(k) for s in (1, -1)]
                if k == U:
                    return [field(k) - field(E)]
                if k == E:
                    return [field(E) - field(D), 3 * field(D) - field(E)]
                return [field(k)]

            for a, b in product(parts(i), parts(j)):
                model.ge(bilinear(lost, a, b, r))

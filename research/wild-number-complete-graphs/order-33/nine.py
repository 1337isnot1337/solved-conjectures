"""Refine ../order-39/nine.py and also allow nonblocking passing hubs."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb

from check_blocker_catalog import decode_pivot
from levels import forward
from arms import down9, up9

from frame import win, B, D, E, Form, I, M, U, bilinear, combine, field, integrated, variable


def lower_bounds(covers):
    """Bound squared vertex degrees after adjoining any further triples."""
    degrees = {b: 10**6 for b in range(28, 43)}
    scores = degrees.copy()
    parity_count = 0
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(9), 2)]
    with open(covers) as f:
        seen = set()
        for line in f:
            k, g, p = map(int, line.split())
            family = decode_pivot(g, p)
            assert k == len(family) and 28 <= k <= 42
            raw = [sum(bool(x & (1 << i)) for x in family) for i in range(9)]
            d = tuple(sorted(raw))
            if k < 34:
                assert d[-1] == 28
            m2 = sum(comb(sum((x & u) == u for x in family), 2) for u in pairs)
            assert m2 >= (168 if k < 40 else 150) and 2 * m2 + 3 * k >= 420
            pivot = sum(1 << i for i in range(9) if raw[i] == 12)
            parity = (
                k == 40 and pivot.bit_count() == 5 and all((x & pivot).bit_count() % 2 for x in family)
            )
            if parity:
                assert m2 == 150 and sum(y * y for y in d) == 1620
                parity_count += 1
            else:
                q = [sum((x & u) == u for x in family) for u in pairs]
                for b in range(k, 43):
                    scores[b] = min(scores[b], sum(comb(i, 2) for i in q))
                    for _ in range(3):
                        q[q.index(min(q))] += 1
            if d in seen and not parity:
                continue
            if not parity:
                seen.add(d)
            v = list(d)
            for b in range(k, 43):
                if not parity or b != 40:
                    degrees[b] = min(degrees[b], sum(y * y for y in v) - b * b)
                for _ in range(3):
                    v[v.index(min(v))] += 1
    assert all(0 <= n < 10**6 for n in degrees.values())
    assert parity_count > 0 and (degrees[40], scores[40]) == (88, 194)
    # A triple added to a parity family creates at least nine new pair collisions.
    scores[41] = min(scores[41], 159)
    scores[42] = min(scores[42], 168)
    return degrees, scores


S = (3, "S")
Z = (3, "Z")
R = (3, "R")


def bands(frame, both):
    frame.down9, frame.up9 = {}, {}
    degrees, scores = both
    # 85 denotes the special size-40 family. Negative keys hold
    # the size distribution of the nonblocking band.
    steps = (28, 34, 40, 85)
    model = frame.model
    count = {k: variable("count", k) for k in range(28, 85)}
    count.update({-k - 1: variable("escape", k) for k in range(82)})
    count[85] = variable("parity40")
    model.ge(*count.values())

    def weight(a, k):
        return count[85 if a == 85 else k if a else -k - 1]

    basic = list(frame.fields)
    p, b, u, e, d, m, s, z, r = map(field, [I, B, U, E, D, M, S, Z, R])

    @cache
    def moment(a, i, j, l):
        if i[0] > j[0] or i[0] == j[0] and i[1] > j[1]:
            return moment(a, j, i, l)
        if i == I and j == I:
            return sum(weight(a, x) for x in band[a])
        if i == I and j == B:
            return sum(F(x, 84) * weight(a, x) for x in band[a])
        if (i == S or j == S) and a == 28:
            other = j if i == S else i
            if other == I:
                return F(1, 3) * moment(a, I, I, 0)
            if other == S:
                return F(l, 9) * moment(a, I, I, 0)
            if other == B:
                diag = moment(a, S, I, 0)
            elif other in (D, E, R, Z):
                diag = moment(a, I, Z if other in (Z, E) else R, 0)
            else:
                diag = variable("centre", a, other)
            base = F(1, 3) * moment(a, I, other, 0)
            return base + F(l - 1, 2) * (diag - base)
        if l == 3:
            if i == B or j == B:
                return moment(a, I, j if i == B else i, 0)
            if i == D and j in (D, E, R, Z):
                return moment(a, I, j, 0)
            if i == R and j in (R, Z):
                return moment(a, I, j, 0)
            if i == E and j == R:
                return moment(a, I, Z, 0)
            if i == E and j == Z:
                return moment(a, Z, Z, 3)
        if not l and i in (R, Z) and j in (R, Z):
            return Form()
        return variable("band", a, i, j, l)

    band = {a: range(a, b) for a, b in zip(steps, steps[1:])}
    band[85] = range(40, 41)
    band[0] = range(82)
    for a, values in band.items():
        star = a == 28
        local = basic + ([S, Z, R] if star else [])

        def x(i, j, l):
            return moment(a, i, j, l)

        def pair(v, w, l=3):
            return bilinear(x, v, w, l)

        def mean(v):
            return pair(p, v)

        down9(frame, a, pair, mean)
        up9(frame, a, x, basic)
        model.ge(pair(27 * p - u, u - b - e + d))
        for level in range(4):
            slots = [j for j in local if j[0] >= level and (j != S or level < 2)]
            model.mat(9, level, ("band", a), slots, lambda i, j: integrated(9, level, i, j, x))
        model.eq(integrated(9, 0, B, B, x) - sum(F(k * k, 84**2) * weight(a, k) for k in values))
        p0, b0, g0 = x(I, I, 0), x(I, B, 0), x(B, B, 0)
        w0 = 0 * win if a else win
        model.ge(p0 - 3 * b0 + 3 * g0 - w0, 3 * b0 - p0 - 2 * g0 + w0, p0 - 2 * b0 + g0 - w0)
        if not a:
            model.ge(280 * win - p0)
        else:
            model.ge(
                integrated(9, 1, B, B, x)
                - sum(F(20 if a == 85 else degrees.get(k, 0), 84**2) * weight(a, k) for k in values)
            )
            model.ge(
                756 * x(B, B, 2)
                - sum(
                    (
                        150
                        if a == 85
                        else max(
                            9 * k - 216, scores.get(k, 0), 168 if k < 40 else 150, F(420 - 3 * k, 2)
                        )
                    )
                    * weight(a, k)
                    for k in values
                )
            )
        # Each point-pair has at most three rooted labels.
        model.eq(pair(e - d, e - d, 2))
        model.ge(
            3 * pair(d, d, 2) - 2 * pair(e, d, 2),
            3 * mean(e) - pair(e, e) - 6 * pair(e, e, 2),
            27 * p0 - 84 * mean(e),
        )
        if a == 85:
            # S is the five-set meeting B oddly, J is the orbit of triples within S.
            def inner(g):
                return 5 * pair(b, g, 0) - 2 * mean(g)

            for g in (e, d, u, m, b):
                model.eq(
                    20 * pair(b, g, 0) + 90 * pair(b, g, 1) - 54 * mean(g),
                    5 * pair(b, g, 0) + 9 * pair(b, g, 2) - 6 * mean(g),
                )
            model.eq(84 * inner(b) - 10 * p0)
            for g in (e - d, 3 * d - e, b - d, u - b - e + d, u + m - 2 * e, u - m):
                model.ge(inner(g), mean(g) - inner(g))
            model.ge(10 * p0 - 84 * inner(e), 4 * p0 - 84 * inner(e - d))
        non = [p - b, b - d, e - d, 3 * d - e, u - b - e + d]
        if star:
            model.ge(11 * p0 - 84 * mean(z), 6 * mean(z) - 2 * pair(z, z) - 18 * pair(z, z, 2))
            non = [
                p - b,
                s - r,
                b - s - d + r,
                z - r,
                e - z - d + r,
                3 * r - z,
                3 * (d - r) - e + z,
                u - b - e + d,
            ]
        non.extend([u + m - 2 * e, u - m])
        model.ge(
            pair(u, u) - 3 * mean(u) + 2 * mean(b),
            pair(u - e, u - e - p),
            33 * mean(u - b) - pair(u, u - p),
        )
        for v in non:
            mu = mean(v)
            mb = combine((pair(b, v, l) for l in range(4)), forward(9, 3, 3)[0])
            model.ge(mu, 84 * mb - values.start * mu, (values.stop - 1) * mu - 84 * mb)
            if a:
                model.ge(3 * pair(b, v, 1) - mu)
        for l in range(4):
            for v, w in combinations_with_replacement(non, 2):
                model.ge(pair(v, w, l))

    def total(i, j, l):
        return sum(moment(a, i, j, l) for a in band)

    for i, j in combinations_with_replacement(basic, 2):
        for l in range(min(i[0], j[0]) + 1):
            model.eq(total(i, j, l) - frame.moment(i, j, l))

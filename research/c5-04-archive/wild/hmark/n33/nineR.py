"""Local restrictions from the nine-point blocking families."""
from frame import *
from check_blocker_catalog import decode_pivot


def lower_bounds(covers):
    degrees = {b: 10**6 for b in range(28, 43)}
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(9), 2)]
    with open(covers) as f:
        seen = set()
        for line in f:
            k, g, p = map(int, line.split())
            family = decode_pivot(g, p)
            assert k == len(family) and 28 <= k <= 42
            d = tuple(sorted(sum(bool(x & (1 << i)) for x in family) for i in range(9)))
            if k < 34:
                assert d[-1] == 28
            m2 = sum(comb(sum((x & u) == u for x in family), 2) for u in pairs)
            assert m2 >= (168 if k < 40 else 150) and 2*m2+3*k >= 420
            if k == 40 and m2==150:
                continue
            if d in seen:
                continue
            seen.add(d)
            v = list(d)
            for b in range(k, 43):
                degrees[b] = min(degrees[b], sum(y*y for y in v)-b*b)
                for _ in range(3):
                    v[v.index(min(v))] += 1
    assert all(0 <= n < 10**6 for n in degrees.values())
    return degrees


S = (3, "S")
Z = (3, "Z")
R = (3, "R")


def bands(frame, degrees, steps=(28, 34, 40, 85), detailed=True):
    model = frame.model
    count = {k: variable("count", k) for k in range(28, 85)}
    model.ge(*count.values())
    basic = list(frame.fields)
    extra = [(3, j) for j in (1, 7, 8)] if detailed else []
    labels = basic+extra
    p, b, u, e, d, m, s, z, r = map(field, [I, B, U, E, D, M, S, Z, R])

    @cache
    def moment(a, i, j, l):
        if i[0] > j[0] or i[0] == j[0] and str(i[1]) > str(j[1]):
            return moment(a, j, i, l)
        if i == I and j == I:
            return sum(count[x] for x in band[a])
        if i == I and j == B:
            return sum(F(x, 84)*count[x] for x in band[a])
        if (i == S or j == S) and a == 28:
            other = j if i == S else i
            if other == I:
                return F(1, 3)*moment(a, I, I, 0)
            if other == S:
                return F(l, 9)*moment(a, I, I, 0)
            if other == B:
                diag = moment(a, S, I, 0)
            elif other in (D, E, R, Z):
                diag = moment(a, I, Z if other in (Z, E) else R, 0)
            else:
                diag = variable("centre", a, other)
            base = F(1, 3)*moment(a, I, other, 0)
            return base+F(l-1, 2)*(diag-base)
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
    for a, values in band.items():
        star = a == 28
        local = labels+([S, Z, R] if star else [])
        def x(i, j, l):
            return moment(a, i, j, l)
        def pair(v, w, l=3):
            return bilinear(x, v, w, l)
        def mean(v):
            return pair(p, v)
        for level in range(4):
            slots = [j for j in local if j[0] >= level and (j != S or level < 2)]
            model.mat(9, level, ("band", a), slots,
                      lambda i, j: integrated(9, level, i, j, x))
        model.eq(integrated(9, 0, B, B, x)-sum(F(k*k, 84**2)*count[k] for k in values))
        g=variable("parity")
        model.ge(integrated(9, 1, B, B, x)-sum(F(degrees.get(k, 0), 84**2)*count[k] for k in values)+(F(degrees[40]-20,84**2)*g if 40 in values else Form()))
        if 40 in values:model.ge(g,count[40]-g)
        rr=9*moment(a,I,B,0)-3*moment(a,I,I,0)-6*x(B,B,0)
        model.ge(rr,rr-sum(F(min(10*(k-28),60-10*(k-34)),280)*count[k] for k in values if k<=40))
        model.ge(756*x(B, B, 2)-sum(max(9*k-216, 168 if k < 40 else 150, F(420-3*k, 2))*count[k] for k in values))
        non = [p-b, b-d, e-d, 3*d-e, u-b-e+d]
        if star:
            non = [p-b, s-r, b-s-d+r, z-r, e-z-d+r, 3*r-z, 3*(d-r)-e+z, u-b-e+d]
        if detailed:
            first, last, end = map(field, extra)
            middle = u-e-first-last-end
            mid = m-e-F(3, 4)*(first-last)+end
            tails = [first, middle, last, end]
            non.extend([first, last, end, F(1, 2)*middle+mid, F(1, 2)*middle-mid])
            for v in tails:
                model.ge(pair(v, v-p))
        else:
            non.extend([u+m-2*e, u-m])
        model.ge(pair(u, u)-3*mean(u)+2*mean(b), pair(u-e, u-e-p),
                 33*mean(u-b)-pair(u, u-p))
        for v in non:
            mu = mean(v)
            mb = combine((pair(b, v, l) for l in range(4)), forward(9, 3, 3)[0])
            model.ge(mu, 84*mb-a*mu, (values.stop-1)*mu-84*mb, 3*pair(b, v, 1)-mu)
        for l in range(4):
            for v, w in combinations_with_replacement(non, 2):
                model.ge(pair(v, w, l))
    def total(i, j, l):
        return sum(moment(a, i, j, l) for a in band)
    for i, j in combinations_with_replacement(basic, 2):
        for l in range(min(i[0], j[0])+1):
            model.eq(total(i, j, l)-frame.moment(i, j, l))
    if detailed:
        def outside(i, j, l):
            return frame.raw(i, j, l)-total(i, j, l)
        for level in range(4):
            slots = [i for i in labels if i[0] >= level and i != B]
            model.mat(9, level, "detail", slots,
                      lambda i, j: integrated(9, level, i, j, outside))


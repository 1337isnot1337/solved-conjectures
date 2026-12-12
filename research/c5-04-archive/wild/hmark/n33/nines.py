"""Local restrictions from the nine-point blocking families."""
from frame import *
from check_blocker_catalog import decode_pivot


def lower_bounds(covers):
    import pickle
    return pickle.load(open("costsR.pkl","rb"))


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
        if 40 in values:model.ge(g,count[40]-g)
        rd=Form();md=Form();vd=Form()
        for k in values:
            t=count[k]-(g if k==40 else Form())
            columns=degrees.get(k,[(10 if k!=84 else 0,9*k-216,0)])
            if len(columns)>1:
                w=[variable('minor',k,j)for j in range(len(columns))]
                model.eq(sum(w)-t)
                model.ge(*w)
            else:w=[t]
            if k==40:columns=columns+[(0,150,20)];w=w+[g]
            for wt,(r1,m1,d1)in zip(w,columns):
                rd+=r1*wt
                md+=m1*wt
                vd+=max(d1,840-28*k+r1+2*m1)*wt
        rr=9*moment(a,I,B,0)-3*moment(a,I,I,0)-6*x(B,B,0)
        model.ge(rr-rd*F(1,280),x(B,B,2)-F(1,756)*md,
                 integrated(9,1,B,B,x)-F(1,84**2)*vd)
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


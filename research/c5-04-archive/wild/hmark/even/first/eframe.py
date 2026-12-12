"""Rational inequalities for the even frame problem."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

from levels import Form, atom, forward, backward, inverse_norm


I = (0, "I")
B = (3, "B")
U = (3, "U")
E = (3, "E")
D = (3, "D")
M = (3, "M")
import os
N=int(os.getenv("ORDER","34"))
Z,H,Q,L=(1,"Z"),(3,"H"),(4,"E"),(1,"R")
S, T = (1,"B"), (1,"U")
W = (N-1)*comb(N//2,2)
density = F(W,comb(N,4))
one = atom("one")
rho = atom("rho")
delta = atom("delta")
mass = one-delta
hist = [one-3*delta+rho, 3*delta-2*rho, rho-delta]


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
                    z[key] = z.get(key, 0) + coeff*w
    return z


def integrated(h, r, i, j, at):
    a, b = i[0], j[0]
    weights = forward(h, a, b)[r]
    return combine((at(i, j, l) for l in range(len(weights))), weights)


def terms(t, i):
    a, p = i
    if isinstance(p, int):
        return [(p, 1)]
    if p == "Z":return [(1,1)]
    if p == "H":return [(t,1)]
    if p == "E":
        return [(0, 1)]
    if p == "M":
        return [(j, 1-F(2*j, t)) for j in range(t+1)]
    assert p == "U"
    return [(j, 1) for j in range(t+1)]


def parity(h, i):
    a, p = i
    if h != 2*a or p not in ("B", "M", "U"):
        return 0
    return -1 if p == "M" else 1


def admissible(h, r, i):
    return i[0] >= r and parity(h, i) != -(-1)**r


def field(tag):
    return Form({tag: 1})


def bilinear(at, i, j, l):
    return sum((c*d*at(x, y, l if x[0] and y[0] else 0)
                for x, c in i.items() for y, d in j.items() if c and d), Form())


class Frame:
    def __init__(self, model, h, cap=9, marks=24):
        self.h, self.model, self.t = h, model, (N-h)//3
        self.sizes = [a for a in range(1,min(h//2,cap)+1) if a%3 != 2]
        self.fields = [I,Z]+([Q] if h>=10 else [H] if h==7 else [])
        for a in self.sizes:
            self.fields.extend((a, v) for v in ("BUM" if h <= marks else "BU"))
        self.p = self.avg(I)
        self.grams()
        self.constraints()

    def avg(self, i):
        return self.moment(I, i, 0)

    @cache
    def moment(self, i, j, l):
        if i > j:
            return self.moment(j, i, l)
        if i == I:
            if self.h == 4 and j == S:
                return self.avg(I)
            if parity(self.h, j) == -1:
                return Form()
            return variable(self.h, j)
        if self.h == 4 and i == S:
            return self.avg(j)
        a, p = i
        b, q = j
        si, sj = parity(self.h, i), parity(self.h, j)
        if si*sj == -1:
            return Form()
        alt = b-l if si else a-l
        if si or sj:
            if alt < l:
                return (si or sj)*self.moment(i, j, alt)
            if alt == l and (si or sj) == -1:
                return Form()
        if a == b and (l == a or l == 0 and 2*a == self.h):
            if p == "B":
                return self.avg(j)
            if q == "B":
                return self.avg(i)
        if a == b == l and i == D and j in (D, E):
            return self.avg(j)
        return variable(self.h, i, j, l)

    @cache
    def raw(self, i, j, l):
        if i == I:
            return one if j == I else atom("mean", self.h, j)
        if j == I or i[0] > j[0]:
            return self.raw(j, i, l)
        return atom("raw", self.h, i, j, l)

    def grams(self):
        model, h = self.model, self.h
        for r in range(max(self.sizes)+1):
            keys = [i for i in self.fields if admissible(h, r, i)]
            if not keys:
                continue
            def g(i, j):
                return integrated(h, r, i, j, self.moment)
            def outside(i, j):
                v = integrated(h, r, i, j, self.raw)
                return v if type(i[1]) == int or type(j[1]) == int else v-g(i, j)
            model.mat(h, r, "pass", keys, g)
            raw = [i for i in keys if i[1] != "B"]
            if not r:
                raw.extend((0, j) for j in range(2, self.t+1, 2))
            if raw:
                model.mat(h, r, "outside", raw, outside)

    def constraints(self):
        model, avg, m, h = self.model, self.avg, self.moment, self.h
        model.ge(self.p, one-self.p)
        if h==N-3:
            model.eq(self.p-one)
        fields = {}
        self.flags=fields
        for a in self.sizes:
            i,j=(a,"B"),(a,"U")
            b,u=avg(i),avg(j)
            uu=m(j,j,a)
            model.ge(b,self.p-b,u-b,uu-3*u+2*b,(N-1)*(u-b)-uu+u,
                     self.raw(j,j,a)-self.raw(I,j,0)-uu+u)
            V = [field(I)-field(i),field(i),field(j)-field(i)]
            if (a,"M") in self.fields:
                tail=field(j)-field((a,"M"))
                head=field(j)+field((a,"M"))
                if a%2:tail-=F(2,self.t)*field(j)
                if (self.t-a)%2:head-=F(2,self.t)*field(j)
                V.extend([head,tail])
            f=Z if a==1 else H if h==7 and a==3 else Q if a==4 else None
            if f:
                F0=field(f)
                W0=field(j)-F0
                V.extend([F0,W0])
                r=1 if a==1 else self.t if f==H else 0
                mu,mu2=avg(f),m(f,f,a)
                model.ge(mu2-mu, self.raw(f,f,a)-self.raw(I,f,0)-mu2+mu,
                         bilinear(m,W0,W0-field(I),a))
                if f!=Z:
                    V.extend([3*field(i)-F0])
                    model.ge(3*mu-mu2,3*self.raw(I,f,0)-3*mu-self.raw(f,f,a)+mu2)
                if (a,"M") in self.fields:
                    c=field((a,"M"))-(1-F(2*r,self.t))*F0
                    Wlo=r+2 if r<=1 else a%2
                    Whi=r-2 if r>1 else self.t-(self.t-a)%2
                    if Wlo<=Whi:V.extend([(1-F(2*Wlo,self.t))*W0-c,c-(1-F(2*Whi,self.t))*W0])
            fields[a]=V
            for v in V:model.ge(bilinear(m,field(I),v,0))
        for a,b in combinations_with_replacement(self.sizes,2):
            for l in range(a+1):
                model.ge(self.raw((a,"U"),(b,"U"),l)-m((a,"U"),(b,"U"),l))
                for x,v in enumerate(fields[a]):
                    for y,w in enumerate(fields[b]):
                        if a<b or x<=y:model.ge(bilinear(m,v,w,l))
        model.ge(3*self.t*self.p-h*avg(Z))
        for a in self.sizes:
            for v in fields[a]:
                model.ge(3*self.t*bilinear(m,field(I),v,0)-
                    h*combine((bilinear(m,field(Z),v,i) for i in range(2)),forward(h,1,a)[0]))
        q=h//3
        if q>=2 and 3*((q+1)//2)-2<=max(self.sizes) and max(a for a in range(h//2+1) if a%3!=2)<=max(self.sizes):
            for a in self.sizes:
                for s,z in product((0,1),combinations_with_replacement(range(4),q)):
                    if sum(z)+s!=a:continue
                    cuts=Counter()
                    for k in range(q):
                        for subset in combinations(z,k):
                            b=3*k+1
                            i=s+sum(subset)
                            if b>h//2:b,i=h-b,a-i
                            cuts[(b,"B"),i]+=1
                    for v in fields[a]:
                        model.ge(sum(w*bilinear(m,v,field(i),l)
                            for (i,l),w in cuts.items())-bilinear(m,v,field(I),0))


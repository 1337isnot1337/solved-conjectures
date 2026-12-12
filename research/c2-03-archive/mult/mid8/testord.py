import z3 as z
from itertools import combinations as comb
from sys import argv
import resource
def check(case):
    pts=[1<<i for i in range(8)]
    V=sum(pts);C=sum(pts[:4]);E=V-C
    w=[z.Real("w%d"%x) for x in range(V+1)]
    t=z.Real('t')
    p=30-t
    s=z.SolverFor("QF_LRA")
    s.add(w[0]==0,w[V]<=60,t>=12,t<=15)
    def inc(x,A):return w[A+x]-w[A]
    for i,x in enumerate(pts):
        s.add(w[x]>=0)
        for y in pts[:i]:
            for A in range(V+1):
                if not (A&(x|y)):s.add(inc(x,A+y)>=inc(x,A))
        if x&C or case=='heavy':
            A=sum(pts[4*(i//4):i])
            for y in pts[i+1:4*(i//4+1)]:
                s.add(w[A+x]>=w[A+y],z.Implies(w[A+x]==w[A+y],w[V-x]<=w[V-y]))
    for x in pts[:4]:
        s.add(inc(x,C-x)>t)
    a,b,c,d=pts[4:]
    if case=='heavy':
        for x in pts[:4]:
            s.add(inc(x,C-x)>p)
        for x in pts[4:]:
            s.add(inc(x,C)<=t)
    else:
        s.add(w[C]<20,inc(b,C+a)>20)
        if case=='path':
            s.add(inc(c,C+b)>20)
            for A in range(d):s.add(w[A+d]==w[A])
        else:
            s.add(inc(a,C+b)>20,inc(c,C+d)>20,inc(d,C+c)>20)
            s.add(w[a]>=w[b],w[c]>=w[d],w[a]>=w[c])
    for triple in comb(pts,3):
        A=sum(triple)
        left=[x for x in pts if not x&A]
        high=z.Or(*[inc(x,A)>p for x in left])
        bad=[high]
        for x in left:
            F=A+x
            arcs=[z.Or(*[inc(y,F+u)>20 for y in left if y not in (u,x)]) for u in left if u!=x]
            bad.append(z.And(inc(x,A)>t,w[F]<20,*arcs))
        for x,y in comb(left,2):
            F=A+x+y
            bad.append(z.And(inc(x,A)>t,inc(y,A)>t,w[F]<40,z.Or(*[inc(u,F)>20 for u in left if u not in (x,y)])))
        for X in comb(left,3):
            bad.append(z.And(*[inc(x,A)>t for x in X]))
        s.add(z.Or(*bad))
    r=s.check()
    print(case, r,resource.getrusage(resource.RUSAGE_SELF).ru_utime,flush=True)
    if r==z.sat:
        m=s.model()
        print(m.eval(t))
        W=[m.eval(x).as_fraction() for x in w]
        for A in range(V+1):
            if A and all(W[A]>W[A-x] for x in pts if x&A):
                print("".join(str(1+i) for i,x in enumerate(pts) if A&x),W[A])
for case in argv[1:]:check(case)

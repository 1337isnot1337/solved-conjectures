from ast import literal_eval
from sys import argv
from itertools import combinations
import z3 as z
pts=[1<<i for i in range(8)]
V=sum(pts)
def decode(v):return sum(1<<(int(x)-1) for x in v)
def model(sets):
    w=[z.Real(f"w{i}") for i in range(256)]
    s=z.SolverFor("QF_LRA")
    d=z.Real("d")
    H=80+d
    s.add(28<=d,d<=40,w[0]==0,w[V]<=240)
    for i,x in enumerate(pts):
        s.add(w[x]>=0,w[V]-w[V-x]<=H)
        for y in pts[:i]:
            for A in range(V):
                if not A&(x|y):
                    s.add(w[A+x]+w[A+y]<=w[A]+w[A+x+y])
    t=200/3-2*d/3 if False else (200-2*d)/3
    p=t+20+d;q=t+d;u=H-20
    req={'t':t,'r':60,'p':p,'q':q,'s':u,'d':80}
    F={}
    for v,x,c in sets:
        A=decode(v)
        l=z.Bool(v+"-"+x+"-"+c)
        s.add(z.Implies(l,w[A+decode(x)]-w[A]>req[c]))
        F[l]=(v,x,c)
    r=s.check(*list(F))
    print(r)
    if r==z.sat:
        m=s.model()
        print(m[d])
        W=[m.eval(x).as_fraction() for x in w]
        for A in range(V+1):
            if A and all(W[A]>W[A-x] for x in pts if A&x):
                print("".join(str(1+i) for i,x in enumerate(pts) if A&x),W[A])
    else:
        core=list(s.unsat_core())
        for x in core[:]:
            if x in core and s.check(*[y for y in core if not y.eq(x)])==z.unsat:core=list(s.unsat_core())
        print([F[x] for x in core],flush=True)
def read(file):
    fields=[]
    for line in open(file):
        if not line[0].isdigit() and not line.startswith('D '):continue
        v,rest=line.strip().split(' ',1)
        if v=='D':
            for A,l in literal_eval(rest):
                for x in l:fields.append((A,x,'d'))
            model(fields)
            fields=[]
        else:
            for c,s in zip('tqp' if len(v)==2 else 'rs',literal_eval(rest)):
                for x in s:fields.append((v,x,c))
read(argv[1])

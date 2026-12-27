"""Fibre product check for the malnormality lemma. G is replaced by test groups with a finite symmetric set B without involutions."""
import itertools,sys
def red(w):
    o=[]
    for c in w:
        if o and o[-1]==-c:o.pop()
        else:o.append(c)
    return tuple(o)
class Free:
    def __init__(s,k,r):
        g=[i for j in range(1,k+1) for i in(j,-j)]; B={()}
        for _ in range(r):B|={red(w+(x,)) for w in B for x in g}
        s.B=B
    e=()
    mul=staticmethod(lambda a,b:red(a+b)); inv=staticmethod(lambda a:tuple(-c for c in reversed(a)))
class Zn: # Z x Z/m, m odd or 0
    def __init__(s,m,r,m1=0):
        s.m=(m1,m); f=lambda x:tuple(a%k if k else a for a,k in zip(x,s.m)); s.f=f; s.e=(0,0)
        s.B={f((a,b)) for a in range(-r,r+1) for b in range(-r,r+1)}
    def mul(s,a,b):return s.f((a[0]+b[0],a[1]+b[1]))
    def inv(s,a):return s.f((-a[0],-a[1]))
class Sym: # permutations: all elements of a finite group given by generators, used only to show what involutions do
    def __init__(s,gens):
        n=len(gens[0]); s.e=tuple(range(n)); B={s.e}
        while True:
            C=B|{s.mul(b,g) for b in B for g in gens}
            if C==B:break
            B=C
        s.B=B
    def mul(s,a,b):return tuple(a[i] for i in b)
    def inv(s,a):
        r=[0]*len(a)
        for i,x in enumerate(a):r[x]=i
        return tuple(r)
def run(name,G):
    B=[b for b in G.B if b!=G.e]; invol=[b for b in B if G.mul(b,b)==G.e]
    P=[];seen=set()
    for b in sorted(B):
        if b not in seen:P.append(b);seen|={b,G.inv(b)}
    co={'o':G.e};cp={'p':G.e};E=[('t','p','o')];J=[]
    for b in P:co[('q',b)]=G.inv(b);J.append(('q',b))
    for b in B:cp[('q1',b)]=G.inv(b);J.append(('q1',b))
    for b in P:E.append(('t',('q1',b),('q2',b)));J.append(('q2',b))
    for j in J:E+=[(('k',j),'o','o'),(('k',j),j,'p')]
    # immersion
    assert len({(l,a) for l,a,b in E})==len(E)==len({(l,b) for l,a,b in E})
    assert len(set(co.values()))==len(co) and len(set(cp.values()))==len(cp)
    ed=[];by={}
    for l,a,b in E:by.setdefault(l,[]).append((a,b))
    for l,x in by.items():
        for (a,b),(c,d) in itertools.product(x,x):
            if (a,b)!=(c,d):ed.append(((a,c),(b,d)))
    cl=[co,cp]
    for i,j in itertools.product((0,1),(0,1)):
        for x,cx in cl[i].items():
            for y,cy in cl[j].items():
                if x!=y:ed.append(((x,y),('G',i,j,G.mul(cy,G.inv(cx)))))
    par={}
    def f(x):
        par.setdefault(x,x)
        while par[x]!=x:par[x]=par[par[x]];x=par[x]
        return x
    cyc=0
    for a,b in ed:
        a,b=f(a),f(b)
        if a==b:cyc+=1
        else:par[a]=b
    V=2+len(co)+len(cp)-2+len(P); rank=(len(E)+len(co)+len(cp))-(V+2)+1
    print(f"{name}: |B|={len(B)+1} involutions={len(invol)} free rank={rank} (expected {2*len(J)}) product edges={len(ed)} independent cycles={cyc}")
run("F2 r=1",Free(2,1));run("F2 r=2",Free(2,2));run("F2 r=3",Free(2,3));run("Z^2 r=2",Zn(0,2));run("Z x Z/5 r=2",Zn(5,2));run("Z/7 x Z/3 all",Zn(3,3,7))
run("A4-free: 7:3 group",Sym([(1,2,3,4,5,6,0),(0,2,4,6,1,3,5)]));run("S3 (involutions)",Sym([(1,0,2),(1,2,0)]));run("Z/2^2 (involutions)",Zn(2,1,2))

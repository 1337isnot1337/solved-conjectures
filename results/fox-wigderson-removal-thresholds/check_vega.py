"""Checks for SPECTRUM.md. Needs python-sat. Takes no arguments.

A failed check prints FAILED and gives exit status 1, also under python -O."""
import itertools, sys
from pysat.solvers import Cadical153
def need(ok,what):
    if not ok: sys.exit("FAILED: "+what)
if len(sys.argv)!=1:
    print("usage: check_vega.py",file=sys.stderr); sys.exit(2)
def vega(i):
    N=3*i-1; A={v:set() for v in list(range(1,N+1))+list('xyabcuvw')}
    def e(p,q): A[p].add(q);A[q].add(p)
    for j in range(1,N+1):
        for d in range(i,2*i): e(j,(j+d-1)%N+1)
    e('x','y')
    for k in range(6): e('avcubw'[k],'avcubw'[(k+1)%6])
    for t in 'abc': e('x',t)
    for t in 'uvw': e('y',t)
    for j in range(1,N+1):
        for t in ('au','bv','cw')[(j>i)+(j>2*i)]: e(j,t)
    return A
def triangle_free(A): return not any(A[p]&A[q] for p in A for q in A[p])
def maximal(A): return all(q in A[p] or A[p]&A[q] for p in A for q in A if p!=q)
def twin_free(A): return len({frozenset(s) for s in A.values()})==len(A)
def hom(A,B):
    X=list(A);Y=list(B);V={(p,q):k+1 for k,(p,q) in enumerate(itertools.product(X,Y))};s=Cadical153()
    for p in X: s.add_clause([V[p,q] for q in Y])
    for p in X:
        for q,q2 in itertools.combinations(Y,2): s.add_clause([-V[p,q],-V[p,q2]])
        for p2 in A[p]:
            for q in Y: s.add_clause([-V[p,q]]+[V[p2,q2] for q2 in B[q]])
    return s.solve()
def minus(A,S): return {p:A[p]-set(S) for p in A if p not in S}
def cone(A): return {**{p:A[p]|{'o'} for p in A},'o':set(A)}
def product(A): return {(p,c):{(q,d) for q in A[p] for d in(1,2,3) if d!=c} for p in A for c in(1,2,3)}
def HJ(J,q):
    H={v:set(J[v]) for v in J}
    for t in ('p','z1','z2','z3'): H[t]=set()
    def e(a,b): H[a].add(b);H[b].add(a)
    for v in J:
        for k in(1,2,3):
            if v[1]!=k: e('z%d'%k,v)
        if v[1]!=1: e('p',v)
    e('p',q); return H
for i in range(2,41):
    A=vega(i)
    need(triangle_free(A),"triangle in the Vega graph, i=%d"%i)
    need(maximal(A),"Vega graph not maximal, i=%d"%i)
    need(twin_free(A) and len(A)==3*i+7,"twins or wrong order, i=%d"%i)
    # negative controls: one edge fewer is not maximal, one edge more gives a triangle
    B={v:set(t) for v,t in A.items()}; B['x'].discard('y'); B['y'].discard('x')
    C={v:set(t) for v,t in A.items()}; C['x'].add('u'); C['u'].add('x')
    need(triangle_free(B) and not maximal(B) and not triangle_free(C),"negative control, i=%d"%i)
    w={j:3 for j in range(1,3*i)}; w[1]=w[2*i]=1
    w.update(x=0,y=2,a=3*i-2,b=3*i-2,c=3*i-3,u=3*i-1,v=3*i-1,w=3*i-2)
    need(set(w)==set(A) and sum(w.values())==27*i-16 and min(sum(w[q] for q in A[p]) for p in A)==9*i-5 and 3*(9*i-5)>27*i-16,"weights, i=%d"%i)
print("Lemmas 2 and 3: i=2..40 OK")
K=lambda n:{a:set(range(n))-{a} for a in range(n)}
for i in(2,3):
    Y=vega(i);J=product(Y);q=('a',1);H=HJ(J,q)
    H0={v:set(s) for v,s in H.items()};H0['p'].discard(q);H0[q].discard('p')
    r=[hom(J,minus(Y,('x',))),hom(H,cone(Y)),hom(H,cone(minus(Y,('x',)))),hom(H,K(3)),hom(H,K(4)),hom(H0,K(3))]
    need(r==[False,True,False,False,True,True],"SAT answers %s, i=%d"%(r,i))
    print("SAT checks i=%d OK"%i)
print("OK")

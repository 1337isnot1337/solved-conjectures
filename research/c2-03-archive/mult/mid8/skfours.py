from itertools import combinations as cb
from pysat.formula import IDPool
from pysat.solvers import Solver
from sys import argv
from time import process_time
pts=tuple(1<<i for i in range(8)); V=255
def sets(k,U=V):
    return (sum(c) for c in cb([x for x in pts if x&U],k))
def out(A):return [x for x in pts if not x&A]
def key(A):return ''.join(str(i+1) for i,x in enumerate(pts) if x&A)
def solve(case):
    s=Solver(name='cadical195')
    pool=IDPool()
    def at(A,x,c):
        assert not A&x
        return pool.id(('cost',A,x,c))
    def rk(A,v):return pool.id(('rank',A,v))
    def add(*clause):s.add_clause(list(clause))
    rates=[(0,0),(48,40),(60,60),(76,80),(80,80),(88,100),(96,100)]
    T,R,Q,D,S,P=range(1,7)
    if case=='third':rates=[(0,0),(360,350),(456,450),(576,575),(600,600),(672,675),(720,725)]
    if case=='fourth':rates=[(0,0),(140,120),(180,180),(230,240),(240,240),(270,300),(290,300)]
    if case=='lo':rates=[(a,a) for a,b in rates]
    if case=='hi':rates=[(b,b) for a,b in rates]
    def plus(v,c):return v[0]+rates[c][0],v[1]+rates[c][1]
    def costly(v):return min(v)>=3*rates[D][0]
    def levels(m):return [0,T,Q,P]+([R,S] if m>=4 else [])+([D] if m>=5 else [])
    book=[{(0,0)}]
    for i in range(2,8):
        book.append(set(w for v in book[-1] for c in levels(i) if not costly(w:=plus(v,c))))
    print([len(q) for q in book])
    for A in range(V):
        m=A.bit_count()
        if m<2: continue
        if m==2:add(rk(A,(0,0)))
        left=out(A)
        costs=sorted(levels(m))
        for x in left:
            for i,c in enumerate(costs[1:]):
                if i:add(-at(A,x,c),at(A,x,costs[i]))
                for y in left:
                    if x!=y:add(-at(A,x,c),at(A+y,x,c))
            for v in book[m-2]:
                for c in costs:
                    test=[-rk(A,v)]+([-at(A,x,c)] if c else [])
                    w=plus(v,c)
                    if not costly(w):test.append(rk(A+x,w))
                    add(*test)
        if m!=2:continue
        for a in sets(2,V-A):
            F=A+a
            for Y in sets(3,V-F):
                add(*[at(A,x,P) for x in out(A) if x&a],*[at(A,x,Q) for x in out(F)],*[at(F,x,S) for x in out(F)],*[at(A,y,T) for y in out(V-Y)],*[at(F,y,R) for y in out(V-Y)],*[at(V-Y,y,D) for y in out(V-Y)])
    # Label the highest threshold hit at the smallest active size first.
    for n in (2,4,5):
        allowed=list(range(1,4)) if False else [c for c in levels(n) if c]
        guard=[] if n==2 else [at(3,4,T)]
        if n==5:guard.append(at(15,16,Q))
        for A in sets(n):
            for x in out(A):
                for c in ([T,Q,P] if n==2 else [Q,S,P] if n==4 else [D]):
                    if c in allowed:add(*guard,-at(A,x,c),at((1<<n)-1,1<<n,c))
    # The first two can exchange labels, and later points are greedy.
    for c in [T,Q,P]:add(-at(6,1,c),at(5,2,c))
    for n in range(4,8):
        A=(1<<n)-1
        for x in out(A):
            for c in levels(n)[1:]:add(-at(A,x,c),at(A,1<<n,c))
    print(case,s.nof_vars(),s.nof_clauses(),process_time(),flush=True)
    ans=s.solve()
    print(case,ans,s.accum_stats(),process_time(),flush=True)
    if not ans:return
    m=set(s.get_model())
    for A in sets(2):
        print(key(A),[key(sum(x for x in out(A) if at(A,x,c) in m)) for c in [T,Q,P]])
    for A in sets(4):
        print(key(A),[key(sum(x for x in out(A) if at(A,x,c) in m)) for c in [R,S]])
    print('D',[(key(A),key(sum(x for x in out(A) if at(A,x,D) in m))) for A in sets(5) if any(at(A,x,D) in m for x in out(A))])
for case in argv[1:]:solve(case)

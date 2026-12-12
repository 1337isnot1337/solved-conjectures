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
    rates=[(0,0),(40,40),(80,80)]
    T,P=1,2
    if case=='lo':rates=[(a,a) for a,b in rates]
    if case=='hi':rates=[(b,b) for a,b in rates]
    def plus(v,c):return v[0]+rates[c][0],v[1]+rates[c][1]
    def costly(v):return min(v)>=240
    def levels(m):return [0,T,P]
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
        for Y in sets(3,V-A):
            add(*[at(A,x,P) for x in left],*[at(A,y,T) for y in out(V-Y)],*[at(V-Y,y,P) for y in out(V-Y)])
    print(case,s.nof_vars(),s.nof_clauses(),process_time(),flush=True)
    ans=s.solve()
    print(case,ans,s.accum_stats(),process_time(),flush=True)
    if not ans:return
    m=set(s.get_model())
    for A in sets(2):
        print(key(A),[key(sum(x for x in out(A) if at(A,x,c) in m)) for c in [T,P]])
    for A in sets(3):
        print(key(A),[key(sum(x for x in out(A) if at(A,x,c) in m)) for c in [T,P]])
    print('D',[(key(A),key(sum(x for x in out(A) if at(A,x,P) in m))) for A in sets(5) if any(at(A,x,P) in m for x in out(A))])
for case in argv[1:]:solve(case)

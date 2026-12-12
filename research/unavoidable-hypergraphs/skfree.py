from itertools import combinations as cb
from pysat.formula import IDPool
from pysat.solvers import Solver
from sys import argv
from time import process_time
pts=tuple(1<<i for i in range(8)); V=255
def sets(k,U=V):
    return (sum(c) for c in cb([x for x in pts if x&U],k))
def out(A):return [x for x in pts if not x&A]
def solve(case):
    s=Solver(name='cadical195')
    pool=IDPool()
    def at(A,x,c):
        assert not A&x
        return pool.id(('cost',A,x,c))
    def rk(A,v):return pool.id(('rank',A,v))
    def add(*clause):s.add_clause(list(clause))
    def extend(v,c):
        a,b,h=v
        return a+(c>=1),min(2,b+(c>=2)),min(3,h+(c>=3))
    def costly(v):return v[0]>=5 or (v[0]>=4 and v[1]>=2) or v[2]>=3
    book=[{(0,0,0)}]
    for i in range(3,8):
        book.append(set(w for v in book[-1] for c in range(4 if i>=5 else 3) if not costly(w:=extend(v,c))))
    for A in range(V):
        m=A.bit_count()
        if m<3:continue
        if m==3:add(rk(A,(0,0,0)))
        left=out(A)
        for x in left:
            for c in range(1,4 if m>=5 else 3):
                if c>1:add(-at(A,x,c),at(A,x,c-1))
                for y in left:
                    if x!=y:add(-at(A,x,c),at(A+y,x,c))
            for v in book[m-3]:
                for c in range(4 if m>=5 else 3):
                    test=[-rk(A,v)]+([-at(A,x,c)] if c else [])
                    w=extend(v,c)
                    if not costly(w):test.append(rk(A+x,w))
                    add(*test)
        if m!=3:continue
        add(*[at(A,x,1) for x in left])
        for Y in sets(3,V-A):
            add(*[at(A,x,2) for x in left],*[at(A,y,1) for y in out(V-Y)],*[at(V-Y,y,3) for y in out(V-Y)])
    C=15
    if case!="free":
        for x in pts[:4]:add(at(C-x,x,2 if case=="heavy" else 1))
        for x in pts[4:]:add(-at(C,x,1))
    a,b,c,d=pts[4:]
    if case=='pair':
        for x,y in [(a,b),(b,a),(c,d),(d,c)]:add(at(C+x,y,3))
    if case=='path':
        add(at(C+a,b,3));add(at(C+b,c,3))
        for x in pts[4:]:add(*[at(C+x,y,3) for y in pts[4:] if y!=x])
    print(case,s.nof_vars(),s.nof_clauses(),process_time(),flush=True)
    ans=s.solve()
    print(case,ans,s.accum_stats(),process_time(),flush=True)
    if not ans:return
    m=set(s.get_model())
    def key(A):return ''.join(str(i+1) for i,x in enumerate(pts) if x&A)
    for A in sets(3):
        print(key(A),[key(sum(x for x in out(A) if at(A,x,c) in m)) for c in [1,2]])
    print('D',[(key(A),key(sum(x for x in out(A) if at(A,x,3) in m))) for A in sets(5) if any(at(A,x,3) in m for x in out(A))])
for case in argv[1:]:solve(case)

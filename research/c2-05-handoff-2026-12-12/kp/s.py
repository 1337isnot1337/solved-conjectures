from itertools import combinations
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
import sys,time,json
def run(n,W,lo,hi,unit,deficit,cap,fix):
 V=range(n);pool=IDPool()
 cs=[(s,tuple(A)) for s in [0,1] for k in range(lo,hi+1) for A in combinations(V,k)]
 C=[pool.id(('c',c)) for c in cs]
 coeff=list(range(1,2*W+1,unit))
 assert coeff and W>=1
 def v(i,x,k):return pool.id((i,x,k))
 def flag(i,x,d):return v(i,x,d+W)
 def sup(i):return sum(1<<j for j in cs[i][1])
 with Solver(name='cadical195') as solver:
    add=solver.add_clause
    for mask in range(1<<n):
        add([C[i] for i,(s,A) in enumerate(cs) if all((mask>>x&1)==s for x in A)])
    if fix:
        add([C[0]])
    for i,(s,A) in enumerate(cs):
        # all weights in {-W,...,W}, or {-1,+1} for W=1 and unit=2
        for x in A:
            add([-v(i,x,1),C[i]])
            for r,nex in zip(coeff,coeff[1:]):add([-v(i,x,nex),v(i,x,r)])
        k=(W*len(A)+deficit+unit-1)//unit
        B=[v(i,x,c) for x in A for c in coeff]
        if k>len(B):
            add([-C[i]])
        else:
            for cl in CardEnc.atleast(B,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses:add([-C[i]]+cl)
        for j,(t,Y) in enumerate(cs[:i]):
            if t==s:
                if set(Y)<=set(A):add([-C[i],-C[j]])
                continue
            overlap=set(A)&set(Y)
            if len(overlap)==1:
                x=next(iter(overlap))
                for r,r2 in zip(coeff,reversed(coeff)):add([-v(i,x,r),-v(j,x,r2)])
    t0=time.process_time()
    solver.conf_budget(cap)
    z=solver.solve_limited()
    print('sat',n,W,lo,hi,unit,deficit,cap,fix,solver.nof_vars(),solver.nof_clauses(),z,time.process_time()-t0,flush=True)
    if z:
        pos={p for p in solver.get_model() if p>0}
        D=[]
        for i,(s,A) in enumerate(cs):
            if C[i] in pos:
                D.append((s,''.join(str(x) for x in A),{str(x):sum(unit for r in coeff if v(i,x,r) in pos)-W for x in A}))
        for b in range(1<<n):assert any(all((b>>int(x)&1)==s for x in t) for s,t,m in D)
        for s,t,m in D:
            assert sum(m.values())>=deficit
            for r,q,p in D:
                if r!=s and len(set(q)&set(t))==1:
                    x=next(iter(set(q)&set(t)));assert m[x]+p[x]<=0
        print('found',len(D),flush=True)
        json.dump(D,open(f'sat{n}-{W}-{lo}-{hi}-{unit}-{deficit}-{fix}','w'))
    return z
if __name__=='__main__':
 if len(sys.argv)>1:run(*(int(x) for x in sys.argv[1:]))
 else:
    for n in [5,6,7]:
        for unit,W in [(2,1),(1,1),(1,2),(1,3),(1,4),(1,6)]:
            if run(n,W,2,min(n-1,4),unit,1,15000,1): break

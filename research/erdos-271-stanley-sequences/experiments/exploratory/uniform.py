"""Synthesize every high prefix's membership for one fixed tail alphabet."""
from pysat.solvers import Solver
from exact_dfa import check
from collections import Counter
from itertools import combinations
from functools import cache
import sys,time

def search(b,D,M,N,H):
    V=b*M
    # Positive CNF variables are the individual root labels (including zero).
    @cache
    def tag(n):
        if n<V:return n+1
        q,r=divmod(n,b)
        return tag(q) if r in D else 0
    tags=[tag(n) for n in range(N)]
    path=[]; ids={};negative=set(); must=set()
    for z,t in enumerate(tags):
        possible=set()
        for y in range((z+1)//2,z):
            u,v=tags[2*y-z],tags[y]
            if not u or not v:continue
            if t:negative.add(tuple(sorted(set((-u,-v,-t)))))
            if z<=H:continue
            if u==v:possible.add(u)
            else:
                p=tuple(sorted((u,v)))
                if p not in ids:ids[p]=V+len(ids)+1
                possible.add(ids[p])
        if z>H:
            if t:possible.add(t)
            must.add(frozenset(possible))
    path.extend(negative);path.append((1,))
    for (a,c),v in ids.items():path.extend(((-v,a),(-v,c),(v,-a,-c)))
    minimal=[]
    for r in sorted(must,key=len):
        if not any(k<=r for k in minimal):
            path.append(tuple(r));minimal.append(r)
    stats=Counter()
    with Solver(name='cadical195',bootstrap_with=path) as solver:
        while solver.solve():
            yes={v for v in solver.get_model() if 0<v<=V}
            rows=[]
            for q in range(M):
                row=[]
                for d in range(b):
                    v=b*q+d
                    row.append(v if v<M else M if v+1 in yes else -1)
                rows.append(row)
            rows.append([M if d in D else -1 for d in range(b)])
            acc=[i for i in range(M) if i+1 in yes]+[M]
            oc,n=check(rows,acc,cap=24000)
            stats[oc]+=1
            if oc not in ('infinitely many omissions','progression'):
                print('candidate',b,D,M,sorted(y-1 for y in yes),oc,n,flush=True)
            solver.add_clause([-v if v in yes else v for v in range(1,V+1)])
    print('family',b,D,M,N,H,len(path),stats,flush=True)
if __name__=='__main__':
    b=int(sys.argv[1]);D=tuple(map(int,sys.argv[2].split(',')))
    for M in map(int,sys.argv[3:]):search(b,D,M,max(1024,48*b*M),4*b*M)

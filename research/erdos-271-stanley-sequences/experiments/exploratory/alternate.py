"""Exact synthesis of alternating low digit masks on ternary Stanley shells."""
from collections import deque,Counter
from functools import cache
from itertools import product
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

def hi(s,d,period):
    if s<0 or d==2:return -1
    if s==0:return int(d!=0)
    return 1+s%period

@cache
def signatures(period=2):
    @cache
    def unit(lane,d):
        i,j,c,ordered=lane
        result=[]
        for x in (0,1):
            ni=hi(i,x,period)
            for y in (0,1):
                if not ordered and x>y:continue
                v=3*c+2*y-x-d
                if abs(v)<=1:result.append((ni,hi(j,y,period),v,ordered or x<y))
        return result
    def step(key,d):
        t,setp=key
        return hi(t,d,period),frozenset(a for lane in setp for a in unit(lane,d))
    root=0,frozenset([(0,0,0,False)])
    states=[];indices={}
    def record(key):
        if key not in indices:
            indices[key]=len(states);states.append(key)
        return indices[key]
    for d in (1,2):record(step(root,d))
    graph=[]
    for key in states:
        graph.append({record(step(key,d)) for d in (0,1,2)})
    # A canonical positive input can have unbounded lengths at exactly the
    # vertices downstream from a directed cycle. Iteratively prune sources.
    pred=[0]*len(states)
    for neighbors in graph:
        for j in neighbors:pred[j]+=1
    q=deque(i for i,v in enumerate(pred) if v==0);short=set()
    while q:
        i=q.popleft();short.add(i)
        for j in graph[i]:
            pred[j]-=1
            if pred[j]==0:q.append(j)
    # Width 1 suffices for covers with target high part zero.
    zero=step(root,0)
    return [(zero,False)]+[(k,i not in short) for i,k in enumerate(states)]

def solve(b,period,source,bigger,smaller,verbose=False):
    from pysat.formula import IDPool
    ids=IDPool();v={(s,d):ids.id(('mask',s,d)) for s in range(period+1) for d in range(b)}
    clauses={(v[0,0],)}
    for s in range(1,period+1):clauses.add(tuple(v[s,d] for d in range(b)))
    conjunctions={}
    for (shape,recurs) in source:
        t,lanes=shape
        for r in range(b):
            dest= v[t,r] if t>=0 else 0
            options=set()
            for first,middle,c,strict in lanes:
                for y in range(b):
                    x=2*y-r+b*c
                    if not 0<=x<b or not strict and not x<y:continue
                    a,z=sorted((v[first,x],v[middle,y]))
                    if a==z:o=a
                    else:
                        k=a,z
                        if k not in conjunctions:
                            ptr=ids.id(('pair',a,z));conjunctions[k]=ptr
                            clauses.update([(-ptr,a),(-ptr,z),(ptr,-a,-z)])
                        o=conjunctions[k]
                    options.add(o)
                    if dest:clauses.add(tuple(sorted({-dest,-a,-z})))
            if recurs:
                if dest:options.add(dest)
                clauses.add(tuple(sorted(options)))
    if bigger is not None:
        count=[v[bigger,d] for d in range(b)]+[-v[smaller,d] for d in range(b)]
        clauses.update(map(tuple,CardEnc.atleast(lits=count,bound=b+1,vpool=ids,encoding=EncType.seqcounter).clauses))
    if bigger is None:
        flags=[]
        for d in range(b):
            a,w=v[1,d], v[2,d]
            f=ids.id(('unequal',d));flags.append(f)
            clauses.add((-f,a,w));clauses.add((-f,-a,-w))
        clauses.add(tuple(flags))
    with Solver(name='cadical195',bootstrap_with=clauses) as solver:
        found=solver.solve()
        if not found:return None
        sol={a for a in solver.get_model() if a>0}
        return [tuple(d for d in range(b) if v[s,d] in sol) for s in range(period+1)]

if __name__=='__main__':
    import sys
    period=int(sys.argv[1]); source=signatures(period)
    print('signatures',period,len(source),'infinite',sum(x[1] for x in source),flush=True)
    for b in map(int,sys.argv[2:]):
        for first,second in product(range(1,period+1),repeat=2):
            if first==second:continue
            result=solve(b,period,source,first,second)
            print('base',b,'larger',first,'smaller',second,'result',result,flush=True)
            if result:raise SystemExit

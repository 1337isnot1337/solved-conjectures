from functools import cache
from itertools import product
from collections import Counter
from pysat.solvers import Solver
from exact_dfa import check
import sys,time

class Family:
    def __init__(self,b,D,M):
        self.b=b;self.D=D;self.M=M
        self.rows=tuple(tuple((b*q+d if q<M else q if d in D else -1) for d in range(b)) for q in range(b*M))
    @cache
    def edge(self,p,d):
        i,j,c,strict=p;b=self.b;out=[]
        for dx,ix in enumerate(self.rows[i]):
            if ix<0:continue
            for dy,iy in enumerate(self.rows[j]):
                if iy<0 or not strict and dx>dy:continue
                h=b*c+2*dy-dx-d
                if abs(h)<=1:out.append((ix,iy,h,strict or dx<dy))
        return tuple(set(out))
    def step(self,state,d):
        p,lanes=state
        return self.rows[p][d] if p>=0 else -1,frozenset(t for q in lanes for t in self.edge(q,d))
    @cache
    def prefix(self,n):
        if not n:return 0,frozenset([(0,0,0,False)])
        return self.step(self.prefix(n//self.b),n%self.b)
    @staticmethod
    def signature(state):
        p,lanes=state
        return p,frozenset((min(i,j),max(i,j)) for i,j,c,st in lanes if c==0 and st)
    def cycle(self,seed,d):
        path=[];idx={}
        while seed not in idx:
            idx[seed]=len(path);path.append(seed);seed=self.step(seed,d)
        return path[idx[seed]:]

def search(b,D,M,maxp,extra=False):
    f=Family(b,D,M);alpha=b*M;aux={};keys={};rules=[]
    def var(a,b):
        if a==b:return a+1
        k=min(a,b),max(a,b)
        if k not in aux:aux[k]=len(aux)+alpha+1
        return aux[k]
    with Solver(name='cadical195') as solver:
        solver.add_clause([1]);seen=set()
        def add(signature,cover=True):
            if (signature,cover) in seen:return
            seen.add((signature,cover))
            p,pairs=signature
            want=[] if p<0 else [p+1]
            for a,b in pairs:
                k=tuple(sorted((a,b)));new=a!=b and k not in aux
                v=var(a,b)
                if new:
                    solver.add_clause([-v,a+1]);solver.add_clause([-v,b+1]);solver.add_clause([v,-a-1,-b-1])
                if p>=0:solver.add_clause([-p-1,-v])
                want.append(v)
            if cover:solver.add_clause(want)
        for p in range(1,maxp+1):
            seed=f.prefix(p);add(f.signature(seed),False)
            for d in range(b):
                for current in f.cycle(seed,d):
                    add(f.signature(current))
                    if extra:
                        for e in range(b):
                            add(f.signature(f.step(current,e)))
            if p%10==0 and not solver.solve():
                print('UNSAT from unbounded rays',b,D,M,'prefixes',p,'signatures',len(seen),'variables',alpha+len(aux),flush=True)
                return
        print('initial result',b,D,M,len(seen),solver.solve(),flush=True)
        tally=Counter()
        while solver.solve():
            yes={i for i in solver.get_model() if 0<i<=alpha};row=[];acc=[]
            for q in range(M):
                row.append([b*q+d if b*q+d<M else M if b*q+d+1 in yes else -1 for d in range(b)])
                if q+1 in yes:acc.append(q)
            row.append([M if d in D else -1 for d in range(b)]);acc.append(M)
            oc,n=check(row,acc,cap=20000);tally[oc]+=1
            if oc not in ('progression','infinitely many omissions'): print('candidate',M,sorted(i-1 for i in yes),oc,n,flush=True)
            solver.add_clause([-i if i in yes else i for i in range(1,alpha+1)])
        print('done',M,tally,flush=True)
if __name__=='__main__':
    b=int(sys.argv[1]);D=tuple(map(int,sys.argv[2].split(',')))
    for M in map(int,sys.argv[3:]):search(b,D,M,4*b*M,True)

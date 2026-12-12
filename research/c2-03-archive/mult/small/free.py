import time,sys
from itertools import permutations, combinations
from fractions import Fraction as F
import z3

def make(s,b):
    H=F(1,2)+s
    rates=[F(0)]+list(b)+[F(0)]
    r=len(rates);V=(1<<r)-1
    pts=[1<<i for i in range(r)]
    check=z3.SolverFor("QF_LRA")
    check.set(timeout=360000)
    W=[z3.Real("w"+str(i)) for i in range(V+1)]
    check.add(W[0]==0,W[V]==1)
    for x in pts:
        check.add(W[x]>=0)
        for y in pts:
            if y>=x:continue
            A=V-x-y
            while True:
                check.add(W[A+x+y]+W[A]>=W[A+x]+W[A+y])
                if A==0:break
                A=(A-1)&(V-x-y)
    for i,x in enumerate(pts):
        S=x-1
        for y in pts[i+1:]:
            check.add(W[S+x]>=W[S+y],z3.Implies(W[S+x]==W[S+y],W[V-x]<=W[V-y]))
    uniq=set()
    for perm in permutations(pts):
        bad=[]
        A=0
        for i in range(r):
            if rates[i]:
                cost=0
                for j in range(i,r):
                    cost+=rates[j]
                    bad.append((A+perm[j],A,str(H-cost)))
            A+=perm[i]
        clause=tuple(sorted(bad))
        if clause not in uniq:
            uniq.add(clause)
            check.add(z3.Or([W[x]-W[y]>z3.RealVal(c) for x,y,c in clause]))
    return check,W,len(uniq)

if __name__=='__main__':
    s,*b=map(F,sys.argv[1:])
    start=time.process_time()
    sol,W,n=make(s,b)
    print('start',s,list(map(str,b)),'T',F(1,2)+s-sum(b),'count',n,time.process_time()-start,flush=True)
    ans=sol.check()
    print(ans,sol.reason_unknown(),time.process_time()-start,flush=True)
    if ans==z3.sat:
        m=sol.model()
        for k in range(1,len(b)+2):
            print(' '.join(''.join(str(i.bit_length()) for i in A)+':'+str(m[W[sum(A)]]) for A in combinations([1<<i for i in range(len(b)+2)],k)))

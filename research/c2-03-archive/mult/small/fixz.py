from itertools import permutations,combinations
from time import process_time
import z3 as zz

def construct(z):
    q=z.Real('s')
    V=63
    pts=[1<<i for i in range(6)]
    check=z.SolverFor("QF_LRA")
    W=[z.Real("w"+str(i)) for i in range(V+1)]
    check.add(W[0]==0,W[V]==1,q>=0,15*q<=2)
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
            check.add(W[S+x]>=W[S+y],z.Implies(W[S+x]==W[S+y],W[V-x]<=W[V-y]))
    for a in pts[:1]:
        for e,f in combinations([x for x in pts if x!=a],2):
            Z=a+e+f
            for w in pts:
                if w & Z:continue
                F=Z+w
                P=[x for x in pts if not x & F]
                bad=[2*(W[a+x]-W[a])>1 for x in [e,f]]
                bad.extend([3*(W[a+w]-W[a])>1,3*(W[Z+w]-W[Z]-q)>1])
                for x in P:
                    bad.extend([3*(W[a+x]-W[a]+q)>1,3*(W[Z+x]-W[Z])>1,2*(W[F+x]-W[F])>1])
                check.add(z.Or(*bad))
    return check,W,q
if __name__=='__main__':
    sol,W,q=construct(zz)
    print('start',process_time(),flush=True)
    sol.set(timeout=720000)
    v=sol.check()
    print(v,process_time(),flush=True)
    if v==zz.sat:
        m=sol.model()
        print('s=',m[q])
        for k in range(1,6):
            print(' '.join(''.join(str(i.bit_length()) for i in A)+':'+str(m[W[sum(A)]]) for A in combinations([1<<i for i in range(6)],k)))

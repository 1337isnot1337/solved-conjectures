import z3 as z
from itertools import combinations as comb, permutations as perm
import sys

def setup(r, included, collect=False):
    pts=tuple(1<<i for i in range(r))
    V=sum(pts)
    w=[z.Real(f"w{i}") for i in range(V+1)]
    b=[z.Real(f"b{j}") if j in included else 0 for j in range(r)]
    H=z.Real('H')
    s=z.SolverFor('QF_LRA')
    s.add(r*H>=1,w[0]==0,w[V]<=1)
    for i in included:
        s.add(b[i]>=0)
    s.add(sum(b)<=H)
    def inc(x,A):return w[A+x]-w[A]
    for i,x in enumerate(pts):
        s.add(w[x]>=0,inc(x,V-x)<=H)
        for y in pts[:i]:
            for A in range(V+1):
                if not A&(x|y):s.add(inc(x,A)<=inc(x,A+y))
        A=sum(pts[:i])
        for y in pts[i+1:]:
            s.add(w[A+x]>=w[A+y])
            s.add(z.Implies(w[A+x]==w[A+y],w[V-x]<=w[V-y]))
    for i in included:
        s.add((H-sum(b[:i+1]))*(i+1)>=1,(H-sum(b[i:]))*(r-i)>=1)
    starts=[0]+sorted(included)
    ranges=[(i,j) for i,j in zip(starts,starts[1:]+[r])]
    for p in perm(pts):
        if any(any(p[k+1]<p[k] for k in range(i,j-1)) for i,j in ranges):continue
        bad=[inc(p[j],sum(p[:i]))+sum(b[i:j+1])>H for i in included for j in range(i,r)]
        s.add(z.Or(*bad))
    return s,pts,b,H,w

def frac(x):
    return str(x)

def report(s,pts,b,H,w):
    res=s.check()
    print(res,flush=True)
    if res!=z.sat:return None
    a=s.model()
    print('H',a[H],'b',*[a[x] if type(x)!=int else 0 for x in b])
    W={i:a[x].as_fraction() for i,x in enumerate(w)}
    for S in W:
        if W[S]>0 and all(W[S]>W[S-x] for x in pts if S&x):
            print(''.join(str(i+1) for i,x in enumerate(pts) if S&x),W[S])
    return a

if __name__=='__main__':
    r=int(sys.argv[1])
    for bits in range(1,1<<(r-1)):
        if len(sys.argv)>2 and bits not in list(map(int,sys.argv[2:])):continue
        included=[i for i in range(1,r) if bits&(1<<(i-1))]
        print(r,bits,included,end=' ',flush=True)
        s,pts,b,H,w=setup(r,included)
        report(s,pts,b,H,w)

from collections import Counter
from itertools import combinations_with_replacement, product, combinations
from functools import cache
def gen(k,r):
    needs=(1,2,2)*2+(3,)*r
    @cache
    def opt(d,m):
        return list(combinations_with_replacement(range(m),d))
    def rec(i,maxi,lst,de):
        if i==len(needs):
            if maxi==k:yield tuple(lst)
            return
        d=needs[i]
        for z in opt(d,min(k,maxi+d)):
            if max(z)>=maxi and not set(range(maxi,max(z)+1))<=set(z):continue
            if (i in [2,5] or i>6) and z<lst[-1]:continue
            used=set(z) if d<3 or len(set(z))>1 else set()
            D=tuple(v+int(j in used) for j,v in enumerate(de))
            if sum(max(0,3-d) for d in D)>sum(needs[i+1:]):continue
            if max(D)>len(needs)-1 and False:continue
            yield from rec(i+1,max(maxi,max(z)+1),lst+[z],D)
    yield from rec(0,0,[],(0,)*k)

@cache
def cut(a,b,c,d,e,f):
    # a,d = outer single incidence, matching two Y and two Z spokes
    profile=(a,b,c,d,e,f)
    ans=10
    for U in product((0,1),repeat=6):
        s=sum((x if i==0 else t-x) for i,t,x in zip(U,(1,2,2,1,2,2),profile))
        s+=int(len(set(U[:3]))>1)+int(len(set(U[3:]))>1)+int(U[0]!=U[3])
        ans=min(ans,s)
    return ans

def tight(L,k):
    for m in range(1,1<<(k-1)):
        x=[sum((m>>i)&1 for i in row) for row in L]
        if cut(*x[:6])+sum(z in (1,2) for z in x[6:])<3:return False
    return True

def minweight(L,k):
    # necessary scores: w<=4 always, <=3 if any incompatibility,
    # <=0 when hit two via private pair fails.
    maxw=[4]*k
    constraints=[]
    for group in (L[:3]+L[6:],L[3:]):
        for z in product(*(set(p) for p in group)):
            S=Counter(z)
            if max(S.values())==1:return None
            if max(S.values())>2:continue
            T=tuple((j,0 if max(row.count(j) for row in group)>=2 and any(row.count(j)>=2 and z[i]==j for i,row in enumerate(group)) else 3) for j,c in S.items() if c==2)
            if len(T)==1:
                j,b=T[0];maxw[j]=min(maxw[j],b)
            if len(T)>1:constraints.append(T)
    # also capacity restriction for groups
    for m in range(1,1<<k):
        q=[j for j in range(k) if m>>j&1]
        b=sum(any(j in row for j in q) for row in L)-1
        if len(q)>b:return None
        constraints.append((tuple(q), b-len(q)))
    return maxw,constraints

def evals(L,k):
    z=minweight(L,k)
    if z is None:return
    A,C=z
    r=len(L)-6;required=2+7*r
    if sum(A)<required:return
    for W in product(*[([4,3] if a==4 else [a]) for a in A]):
        if sum(W)<required:continue
        if any((sum(W[j]==4 for j in U)>b if isinstance(b,int) else not any(W[j]<=v for j,v in (U,b))) for U,b in C):continue
        yield W

if __name__=='__main__':
 import sys
 for r,k in [(0,2),(0,3),(1,3),(1,4),(2,5)]:
    C=Counter();ex={}
    for L in gen(k,r):
        C['gen']+=1
        if not tight(L,k):continue
        C['cut']+=1
        W=list(evals(L,k))
        if not W:continue
        w=max(W,key=sum)
        t=(sum(w),tuple(sorted(w)))
        C[t]+=1;ex.setdefault(t,(L,w))
    print('CASE',r,k,C,ex,flush=True)

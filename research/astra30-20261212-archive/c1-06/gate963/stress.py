from itertools import combinations
from random import Random
R=Random(20261212)
def route(Y,path=()):
 if len(Y)==1:return [(Y[0],path)]
 a=Y[0]; m=min((p-a)&-(p-a) for p in Y[1:]); s=[p for p in Y if ((p-a)&m)!=0]; z=list(set(Y)-set(s))
 return route(z,path+(s,))+route(s,path+(z,))
def aff(S):
 return len(set(x+y for x,y in combinations(S,2)))==10
def cert(k,A):
 C=route(A)
 t=k-3
 roots={tuple(p[0]for p in path[:t]):path for x,path in C if len(path)>=t}
 H=[]
 for pp,p in roots.items():
    B=set(A)-set(y for s in p[:t]for y in s)
    if len(B)<8:continue
    X=next(z for z in combinations(sorted(B)[:8],5)if aff(z)); c=X[-2]
    Z=list(X)+[min(s,key=lambda q:abs(q-c))for s in p[:t]]
    H.append((sum(abs(y-c)for y in Z)-2*(c-min(A)),Z))
 if 27*len(H)>=4*2**t:mode=0
 else:
    mode=1;H=[]
    for x,path in C:
      if len(path)>=k+1:
        B=[min(s,key=lambda q:abs(x-q))for s in path]
        Z=[x]+sorted(B,key=lambda q:abs(x-q))[:k+1]
        H.append((sum(abs(y-x)for y in Z)-2*(x-min(A)),Z))
 cost,S=min(H)
 assert cost<5*(max(A)-min(A)) and len(S)==k+2
 sums={0}
 for x in S:
    U={v+x for v in sums};assert not (U&sums);sums.update(U)
 return mode
res=[0,0]
for k in range(3,9):
 for j in range(6):
    A=R.sample(range(1000001,1400000,2),2**k+1)
    res[cert(k,A)]+=1
    H=[1000001+2*i+R.randrange(70)*(2**(k+1)) for i in range(2**k+1)]
    res[cert(k,H)]+=1
    if k>=6:
        n=2**(k-3);L=[1000001+2*i+2*n*j for i in range(n)for j in range(7)]
        L.extend(1000001+2*n*(7+i) for i in range(n+1))
        res[cert(k,L)]+=1
print(res)

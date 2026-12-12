from fam import *
from fractions import Fraction
from math import inf
Cores=['012 034 135 245','012 013 023 135 235 045','012 013 124 234 135 235 145','012 013 023 123 014 024 124 034 134 234']
def parse(v):return [sum(1<<int(i)for i in t)for t in v.split()]
def get(row):
 a,b,_=row.split(':');G=set(parse(a));W=[list(map(int,s))for s in b.split()]
 m={}
 for a,b in it.combinations(C,2):
  m[a,b]=m[b,a]=min(W[a][c]+W[b][c] for c in C if len({a,b,c})<3 or (1<<a|1<<b|1<<c)in G)
 assert sum(m.values())==2*sum(map(sum,W))
 t=sum(W[a][a]for a in C)
 cost={h:max(0,max(m[a,b]-W[a][c]-W[b][c]for a,b,c in it.permutations(g)))for g,h in zip(P,Q)}
 return t,cost
def cv():
 seen=set();L=[]
 for k,v in enumerate(open('robust.log')):
  t,d=get(v)
  for p in perms:
   wm={perm(h,p):x for h,x in d.items()}
   tag=tuple(wm[x]for x in Q)+(t,)
   if tag not in seen:L.append((t,wm,k,p));seen.add(tag)
 return L
def check(L):
 cores=set(frozenset(perm(x,p)for x in parse(c))for c in Cores for p in perms)
 print('items',len(L),len(cores))
 for i,(X,m) in enumerate(orbits()):
  if i in (0,1,3):continue
  small=[G for G in cores if G.issubset(X)]
  bad=[g for g in range(1024)if not any(sum(1<<X.index(t) for t in G)&g==sum(1<<X.index(t)for t in G) for G in small)]
  b=set(bad)
  mx=[g for g in bad if all((g|1<<a)not in b for a in range(10) if g>>a&1==0)]
  v={}
  for t,h,k,p in L:
   A=sum(1<<a for a,x in enumerate(X) if h[x]>0)
   wt=sum(h[x]for x in X)
   if not wt:raise ValueError(i)
   v[A]=max(v.get(A,0),Fraction(t,wt))
  by={g:max(l for A,l in v.items() if not A&g) for g in mx}
  print(i,len(small),len(mx),co.Counter(map(str,by.values())),flush=True)
  yield X,mx,by
if __name__=='__main__':list(check(cv()))

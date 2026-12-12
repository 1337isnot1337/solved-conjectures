from gates import *
from collections import defaultdict
def enumer(P):
 T=[p for p in P if len(p)==3]
 Q=[p for p in P if len(p)==2]
 centers=set(range(n,n+len(T)))
 R=sorted(sum(P,()),key=lambda x:-2*x%n)
 L=len(R);ranks=[-2*x%n for x in R]
 arcs=[(R[i-1],R[i],((ranks[i]-ranks[i-1])%n)%2) for i in range(L)]
 A=[(x,y,0) for x,y in Q]+[(n+j,x,0) for j,p in enumerate(T) for x in p]
 omit=(L+len(T)-4)//2
 for I in it.combinations(range(L),omit):
  if any((i+1)%L in I for i in I):continue
  B=(set(R)|centers)-{x for i in I for x in arcs[i][:2]}
  t=test(A+[arc for i,arc in enumerate(arcs) if i not in I],B)
  if not t: continue
  E=A[:]
  for i in range(L):
   if i in I:continue
   x=R[i-1]
   while x!=R[i]:
    E.append((x,(x+5)%11,1));x=(x+5)%11
  adj=defaultdict(list)
  for a,b,c in E:
   adj[a].append(b);adj[b].append(a)
  paths=[]
  for x in sorted(B):
   for y in adj[x]:
    u=[x,y]
    while u[-1] not in B:u.append(next(q for q in adj[u[-1]] if q!=u[-2]))
    if u[0]<u[-1]:paths.append(u)
  yield t,tuple(''.join('abcdefghijkz'[x] for x in v) for v in sorted(paths))
def mask(t):
 M=0
 for d in [1,-1]:
  for i in range(11):
   b=tuple((((d*x+i)%11),g) for x,g in t)
   M|=bad(b)
 return M
def key(t):return ''.join('abcdefghijkz'[i].upper() if b else 'abcdefghijkz'[i] for i,b in t)
A={}
for z in reps:
 for t,e in enumer(g(z)):
  A.setdefault(mask(t), (key(t),z,e))
f=0
for ma in A:f|=ma
print('all',len(A),f.bit_count())
for m in sorted(list(A),key=lambda k:sum(map(len,A[k][2])),reverse=True):
 r=0
 for x in A:
  if x!=m:r|=x
 if r==f:del A[m]
for a in A.values():print(*a[:2],' '.join(a[2]))
for w in ('01100110010',):
 for z in ('ab,dgk,ef,hj','ab,dgk','ef,hj,dgk'):
  for t,e in enumer(g(z)):
   r={int(w[x])^b for x,b in t if x<11}
   if len(r)==1:print('T',r.pop()^t[-1][1],key(t),z,' '.join(e))

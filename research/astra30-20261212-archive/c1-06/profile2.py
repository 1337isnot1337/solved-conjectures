from sat1 import *
from collections import Counter,defaultdict
def gen(n,E):
 R=chain(n,E); V=range(n);N=R[1]; W=set(V)
 C=[tuple(sorted([i for i in V if j in R[5][i]])) for j in V]
 assert all(x not in R[5][x] for x in V)
 def indep(W,P):
  if not W:yield frozenset(P);return
  x=min(W);Y=W-{x}
  yield from indep(Y,P)
  yield from indep(Y-N[x],P|{x})
 allI=list(indep(W,set()))
 D={P:W-P for P in allI}
 A={P:tuple(j for j in V if N[j]<=P and not P & R[2][j]) for P in allI}
 T=[(P,i) for P in allI for i in (-1,)+A[P]]
 typ=[(frozenset(r),x+n) for x,r in enumerate(R[2])]
 T+=typ
 def compat(P,i,Q,j):
  if P&Q or frozenset(D[P]-Q) not in D:return False
  if i>=n:
   if j>=n:return j-n in N[i-n]
   return j==i-n
  if j>=n:return i==j-n
  if i!=-1 and i not in Q or j!=-1 and j not in P:return False
  if i>=0 and j>=0:
   if j in N[i]:return False
  return True
 H={t:{u for u in T if compat(*t,*u)} for t in T}
 print('n',n,'I',len(D),'T',len(T),'adj',sum(map(len,H.values()))//2)
 while True:
  bad=set()
  for t,B in H.items():
   P,i=t
   if i>=n:continue
   if i!=-1 and typ[i] not in B:bad.add(t);continue
   parents={j for Q,j in B if j>=0 and j<n}
   if not (P if i==-1 else P-N[i])<=parents:bad.add(t)
  if not bad:break
  H={t:B-bad for t,B in H.items() if t not in bad}
 print('survivors',len(H),Counter(i for P,i in H),sum(map(len,H.values()))//2)
 def names(t):
  P,i=t
  return str(i)+'/' + ''.join('0123456789abcdefghi'[j] for j in sorted(P))
 for x,y in refs(n,E)[:7]:
  p,q=typ[x],typ[y]
  paths=[(f,g,h,w) for f in H[p] for g in H[f] for w in H[q] for h in H[w]&H[g]]
  print(x,y,len(paths))
  if len(paths)<8:
   for path in paths[:4]:print(*map(names,path))
 return H,typ,N
if __name__=='__main__':
 for n,e in [(7,C),(11,C+arm(0,7)+arm(0,9)),(15,Xcase())]:
  gen(n,e)


from itertools import combinations,combinations_with_replacement as cwr,product
from collections import Counter
from functools import cache

# A leaf may be used twice. Unused ordinary contacts are denoted -2.
def conflict(t,p,q):
 if min(p,q)<0 or p==q:return False
 if t=='S':return True
 return p//3==q//3 and min(p,q)%3==0
def lim(t,v):
 return (2 if t=='S' or v%3==0 else 1)
def labels(t):return range(9 if t=='Q' else 3)
@cache
def opts(t,A):
 if t=='S' and max(A)>1:return []
 L=labels(t)
 O=[]
 for B in product(*(list(L)+([] if t=='S' else [-2]) if a==1 else [-2] if a else [-1] for a in A)):
  if B[0]>=0 and B[0]==B[1]:continue
  if any(B.count(p)>lim(t,p) for p in L):continue
  O.append(B)
 return O

def check(types,show=False):
 bad=Counter()
 count=0
 for a,b in cwr(cwr(range(3),2),2):
  for c in cwr(range(3),3):
   E=(a,b,c)
   A={p for p in product(*E) if len(set(p))>1}
   if not any(len(set(q))==3 for q in A):continue
   for B in product(*(opts(t,tuple(e.count(i)for e in E))for i,t in enumerate(types))):
    count+=1
    U=[{v for v in labels(t) if z.count(v)<lim(t,v)} for t,z in zip(types,B)]
    for P in A:
     if any(P[i]==P[j] and conflict(types[P[i]],B[P[i]][i],B[P[j]][j]) for i,j in combinations(range(3),2)):continue
     for i,t in enumerate(types):
      if P.count(i)==0:U[i]=set()
      if P.count(i)==1:U[i]={v for v in U[i] if conflict(t,v,B[i][P.index(i)])}
    m=sum(map(len,U))
    if m<2 or types[2]=="S" and not U[0] and not U[1]: continue
    if m==2 and not any(lim(t,v)==2 and v not in z for t,z,u in zip(types,B,U) for v in u):continue
    if any(not u and (z.count(-1)>=2 or z.count(-1)==1 and not conflict(t,*(v for v in z if v!=-1)))for t,z,u in zip(types,B,U)):continue
    bad[E]+=1
    if show and bad[E]==1: print('bad',E,B,U)
 print(types,count,sum(bad.values()),bad.most_common(4),flush=True)
if __name__=='__main__':
 check('PPP');check('PPQ',True);check('PPS',True)


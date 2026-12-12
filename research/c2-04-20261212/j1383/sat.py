from h2 import good
from linkcnt import *
from itertools import combinations_with_replacement
n=3
m=3*n
big=triples(n+1)
old=triples(n)
def canon(i,j,k):
 if i>=m and j>=m:
  if i==j:return []
  if (i+1)%3!=j%3:i,j=j,i
  return list(range(j%3 if k else (j+1)%3,m,3))
 return [u for u in range(m) if tuple(sorted((i,j,u)))in big]
def ext(a,t):return {(*e,t) for e in combinations(range(m),2) if tuple(sorted(e+(a,)))in big}
def sat(T,L):
 E=set(old)
 for i in range(3):E.update(ext(T[i],m+i))
 for (i,j),k in zip(combinations(range(3),2),L):
  E.update((x,m+i,m+j) for x in canon(T[i],T[j],k))
 return E
def ts(T):
 for L in product(*[range(1+(i!=j and min(i,j)>=m)) for i,j in combinations(T,2)]):
  E=sat(T,L)
  if not good(m+3,E):continue
  w=good(m+3,E|{(m,m+1,m+2)})
  yield L,w
if __name__=='__main__':
 for t in [(9,9,9),(9,9,10),(9,10,10),(9,10,11)]: print(t,list(ts(t)),flush=True)
 for t in combinations_with_replacement(range(12),3):
  if t[0]!=0:continue
  for l,w in ts(t):
   pred=t in big if t[1]<9 else t[0] in canon(t[1],t[2],l[2])
   if w!=pred:print(t,l,w,pred,flush=True)

import sys
sys.path.insert(0,'../work/research/erdos-endpoint-jumps')
from three_check import triples,forbidden,pair
from itertools import combinations,product
from collections import defaultdict,Counter
def links(n=2,weight=4):
 C=forbidden(n)
 for v in combinations(combinations(range(3*n),2),weight):
  z=sum(pair(*p) for p in v)
  if all(z&m!=m for m in C):
   yield v
def good(n,E):
 V=list(range(n))
 N=defaultdict(set)
 for e in E:
  for i,(u,v) in enumerate([(e[1],e[2]),(e[0],e[2]),(e[0],e[1])]):N[u,v].add(e[i])
 for a,b,c in E:
  A,B,C=N[b,c],N[a,c],N[a,b]
  if len(A|B|C)!=len(A)+len(B)+len(C):return False
  for l in (A,B,C):
   if any(N[min(u,v),max(u,v)]&l for u,v in combinations(l,2)):return False
   if any(len(N[min(x,y),max(x,y)]&{a,b,c})>1 for x in l for y in (A|B|C)-l):return False
 return all(sum(t in E for t in combinations(e,3))<5 for e in combinations(V,5))
def cases():
 old=triples(2)
 L=list(links())
 def ext(i,l):return {(*p,i) for p in l}
 for i,h in enumerate(L):
  for j in range(i,len(L)):
   edges=old|ext(6,h)|ext(7,L[j])
   if not good(8,edges):continue
   for a in range(1,7):
    for l in combinations(range(6),a):
     w=edges|{(k,6,7) for k in l}
     if good(8,w):yield i,j,l,w
if __name__=='__main__':
 from numer import optimize
 L=list(links())
 print('links',len(L))
 for i,h in enumerate(L):print(i,''.join(str(u)+str(v)+' ' for u,v in h))
 C=Counter()
 for i,j,l,w in cases():
  E=set(w)
  val,v=optimize(3,E,b=18,steps=650)
  k=(len(l),round(val,6))
  if not C[k]:print(i,j,l,k,' '.join('%.5f'%t for t in v[:8]),flush=True)
  C[k]+=1
 print(C)

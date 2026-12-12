from family import tables
from itertools import combinations
from collections import Counter
def setup(q):
 global Q,E,N,L,Inv,F,minus,pl,mul,div,powr,tr,norm,w,dir0
 Q=q*q
 p=next(x for x in range(2,q+1) if q%x==0)
 E,minus=tables(Q,p);N=Q-1;L={E[i]:i for i in range(N)}
 mul=lambda x,y:E[(L[x]+L[y])%N] if x and y else 0
 div=lambda x,y:E[(L[x]-L[y])%N] if x else 0
 pl=lambda x,y:minus(x,minus(0,y))
 powr=lambda x,k:E[L[x]*k%N] if x else 0
 F=set(E[::q+1]+[0]);tr=lambda x:pl(x,powr(x,q));norm=lambda x:powr(x,q+1)
 w=E[1]
 dir0=tuple(x for x in range(Q) if x not in F)
def make(q,c,S,s=0):
 alt=powr(c,q)
 val=[mul(x,alt if norm(x) in S else c) for x in range(Q)]
 ret=[]
 for i in range(q-1):
  h=E[i]
  D={div(minus(val[pl(x,h)],val[x]),h) for x in range(Q)}
  assert not (D&F)
  ret.append(D)
 return ret
if __name__=='__main__':
 for q in [4,5,7,8,9,11,13]:
  setup(q)
  print(q,'single',[(c,sum(map(len,Ds)),[len(d) for d in Ds]) for c in dir0[:1] for Ds in [make(q,c,{1})]],'need',q*(q-1)**2,'for',14-q)
def summa(q):
 setup(q)
 types={}
 for n in range((q-1)//2+1):
  for I in combinations(range(q-1),n):
   if I and I[0]: continue
   if I and min(tuple(sorted((x-j)%(q-1) for x in I)) for j in I)!=I:continue
   S={E[i*(q+1)] for i in I}
   D=make(q,w,S)
   types[I]=(sum(map(len,D)),len(set.union(*D)),len(set.intersection(*D)))
 print('q',q, 'types',Counter(types.values()))
 import itertools
 opts=set(types.values())
 combos=[]
 def rec(M,low,t,left,acc):
  if t==0:
   if not left:combos.append(acc)
   return
  for a in M:
   if a[0]>=low and a[0]*t<=left:rec(M,a[0],t-1,left-a[0],acc+[a[0]])
 rec(opts,1,14-q,q*(q-1)**2,[])
 print('combos',combos[:8])
